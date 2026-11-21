/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.LateCommit

/-!
# Finite occupied-cell witnesses for late commitments

`CommitPattern.CommittedId` is the semantic positive certificate used by the
late decoder: every code bit and the final seal have their prescribed tile.
This module exposes the same certificate as one finite indexed family of
physical block cells.  The indexed form is designed for later causal-history
arguments, which can turn each occupied-cell equality into a selected placement
occurrence without reopening the decoder proof.

This is still a block-content layer.  A witness records equalities in one raw
macroblock content; it does not assert that the content is reachable, that the
tiles were placed in any order, or that the selected cells are causal ancestors
of a later event.  Those facts belong to the assembly-dynamics layer.
-/

namespace Tile
namespace Blocks
namespace CommitPattern

variable {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*}

/-! ## The finite family of witness cells -/

/-- The cells inspected by one late-commit certificate.  `some i` denotes the
cell carrying code bit `i`, while `none` denotes the final seal cell.  Using an
option type makes finiteness intrinsic and keeps the seal distinct from every
bit index even when the code width is zero. -/
abbrev WitnessCell
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) :=
  Option (Fin P.width)

/-- The block offset represented by a witness-cell index.  Bit indices map to
the pattern's code strip and the extra option point maps to the seal. -/
def witnessOffset
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) :
    P.WitnessCell → Offset simulatorDim scale
  | some i => P.bitCell i
  | none => P.sealCell

/-- Distinct witness indices address distinct block cells.  The bit-bit case is
the pattern's code-cell injectivity, while the mixed cases use the stipulated
separation of the seal from the bit strip. -/
theorem witnessOffset_injective
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) :
    Function.Injective P.witnessOffset := by
  intro a b hab
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some j => exact (P.sealCell_ne_bitCell j hab).elim
  | some i =>
      cases b with
      | none => exact (P.sealCell_ne_bitCell i hab.symm).elim
      | some j =>
          have hij : i = j := P.bitCell_injective hab
          exact congrArg some hij

/-- The simulator tile expected at a witness index for target identifier
`id`.  A bit cell carries the fixed role selected by the corresponding code
bit, and the extra index carries the common seal role. -/
def witnessTile
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (id : Fin P.targetCount) : P.WitnessCell → SimulatorTile
  | some i => P.bitTile (P.code id i)
  | none => P.sealTile

/-- The finite set of block offsets whose occupied values certify one late
commit.  It depends only on the pattern geometry, not on the identifier's bit
values. -/
def witnessOffsets
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) :
    Finset (Offset simulatorDim scale) :=
  Finset.univ.image P.witnessOffset

/-- An offset belongs to the witness set exactly when it is addressed by one
of the finite witness indices. -/
@[simp]
theorem mem_witnessOffsets_iff
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {offset : Offset simulatorDim scale} :
    offset ∈ P.witnessOffsets ↔
      ∃ cell : P.WitnessCell, P.witnessOffset cell = offset := by
  simp [witnessOffsets]

/-- A width-`w` pattern has exactly `w + 1` witness offsets: one for each code
bit and one for the final seal. -/
theorem card_witnessOffsets
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) :
    P.witnessOffsets.card = P.width + 1 := by
  unfold witnessOffsets
  rw [Finset.card_image_of_injective _ P.witnessOffset_injective]
  simp [WitnessCell]

/-! ## Pointwise witness semantics -/

namespace LateCommitWitness

/-- Every indexed witness cell contains the tile prescribed by identifier
`id`.  This predicate is a finite family of positive occupied-cell equalities;
it contains neither absence conditions nor assembly-dynamics assumptions. -/
def Holds
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (id : Fin P.targetCount) : Prop :=
  ∀ cell : P.WitnessCell,
    content (P.witnessOffset cell) = some (P.witnessTile id cell)

/-- The indexed witness is exactly the existing decoder certificate.  The
`none` index supplies the seal conjunct and the `some i` indices supply the
complete code word, so no decoder argument is duplicated here. -/
theorem holds_iff_committedId
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {id : Fin P.targetCount} :
    Holds P content id ↔ P.CommittedId content id := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact h none
    · intro i
      exact h (some i)
  · rintro ⟨hseal, hcode⟩ cell
    cases cell with
    | none => exact hseal
    | some i => exact hcode i

/-- All occupied-cell equalities of a late-commit witness persist under raw
content extension.  The proof applies subconfiguration monotonicity once at
each finite witness index. -/
theorem Holds.mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {small large : P.Content} {id : Fin P.targetCount}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : Holds P small id) :
    Holds P large id := by
  intro cell
  exact hsub (P.witnessOffset cell) (P.witnessTile id cell) (h cell)

/-! ## Connection to executable late decoding -/

section Decode

variable [DecidableEq SimulatorTile]

/-- A finite occupied-cell witness forces the existing late decoder to return
the target tile named by its identifier.  Decoder correctness is reused through
`holds_iff_committedId`; no search proof is repeated. -/
theorem decode_eq_some_of_holds
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {id : Fin P.targetCount}
    (h : Holds P content id) :
    P.decode content = some (P.targetOf id) :=
  P.decode_eq_some_of_committedId ((holds_iff_committedId P).mp h)

/-- Every successful late decode yields an identifier naming the returned
target together with its finite occupied-cell witness.  This is the extraction
interface used by later causal-history code; it makes no claim that witness
cells have already been paired with placement occurrences. -/
theorem exists_holds_of_decode_eq_some
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {target : TargetTile}
    (hdecode : P.decode content = some target) :
    ∃ id : Fin P.targetCount,
      P.targetOf id = target ∧ Holds P content id := by
  rcases P.decode_eq_some_iff.mp hdecode with ⟨id, hid, htarget⟩
  exact ⟨id, htarget, (holds_iff_committedId P).mpr hid⟩

end Decode

end LateCommitWitness
end CommitPattern
end Blocks
end Tile
