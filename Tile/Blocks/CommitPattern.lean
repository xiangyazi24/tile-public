/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.Content

@[expose] public section


/-!
# Permanent finite commit patterns

A macroblock decoder cannot change its answer after the simulator grows.  This
module packages the positive, finite certificate used by a late-commit
decoder: a fixed strip of binary tile roles followed by a distinct seal tile.
Every fact that establishes a commitment is an occupied-cell equality and is
therefore preserved by raw configuration extension.

This layer deliberately has no assembly dynamics.  It does not mention a tile
system, reachability, a scheduler, or the Section 4 construction.  Those later
layers must prove that reachable blocks write exactly one code and place the
seal only after the corresponding branch is ready.
-/

namespace Tile
namespace Blocks

/-- Static data for a finite, permanently readable target-tile code inside one
simulator macroblock.  `targetOf` and `code` are injective so that a complete
bit strip identifies one target tile.  The three simulator roles are fixed
values; target-specific information appears only in the bit pattern. -/
structure CommitPattern
    (simulatorDim : ℕ) (scale : ℕ+)
    (SimulatorTile TargetTile : Type*) where
  /-- Number of target identifiers encoded by this pattern. -/
  targetCount : ℕ
  /-- Number of permanent binary cells in the commit strip. -/
  width : ℕ
  /-- Semantic target tile named by a finite identifier. -/
  targetOf : Fin targetCount → TargetTile
  /-- Distinct identifiers name distinct semantic target tiles. -/
  targetOf_injective : Function.Injective targetOf
  /-- Binary word assigned to a target identifier. -/
  code : Fin targetCount → Fin width → Bool
  /-- Complete binary words distinguish target identifiers. -/
  code_injective : Function.Injective code
  /-- Offset of each permanent code bit inside the macroblock. -/
  bitCell : Fin width → Offset simulatorDim scale
  /-- Distinct bit indices occupy distinct simulator cells. -/
  bitCell_injective : Function.Injective bitCell
  /-- Offset of the final seal, placed only after the word is complete. -/
  sealCell : Offset simulatorDim scale
  /-- The seal never aliases a code-bit cell. -/
  sealCell_ne_bitCell : ∀ i, sealCell ≠ bitCell i
  /-- Fixed simulator tile role representing binary zero. -/
  bit0 : SimulatorTile
  /-- Fixed simulator tile role representing binary one. -/
  bit1 : SimulatorTile
  /-- Fixed simulator tile role certifying completion of the word. -/
  sealTile : SimulatorTile
  bit0_ne_bit1 : bit0 ≠ bit1
  seal_ne_bit0 : sealTile ≠ bit0
  seal_ne_bit1 : sealTile ≠ bit1

namespace CommitPattern

variable {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*}

/-- The finite raw content inspected by a commit pattern. -/
abbrev Content
    (_P : CommitPattern simulatorDim scale SimulatorTile TargetTile) :=
  Blocks.Content simulatorDim scale SimulatorTile

/-- The fixed simulator role corresponding to a Boolean code bit. -/
def bitTile
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (bit : Bool) : SimulatorTile :=
  match bit with
  | false => P.bit0
  | true => P.bit1

/-- A particular binary value is permanently present at one code offset. -/
def BitPresent
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (i : Fin P.width) (bit : Bool) : Prop :=
  content (P.bitCell i) = some (P.bitTile bit)

/-- Every bit of an identifier's code word is present at its fixed offset. -/
def CodePresent
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (id : Fin P.targetCount) : Prop :=
  ∀ i, P.BitPresent content i (P.code id i)

/-- The distinguished completion tile occupies the seal offset. -/
def SealPresent
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) : Prop :=
  content P.sealCell = some P.sealTile

/-- A target identifier is committed when both its complete code and the final
seal are present.  The definition contains only positive occupancy facts. -/
def CommittedId
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (id : Fin P.targetCount) : Prop :=
  P.SealPresent content ∧ P.CodePresent content id

/-- A semantic target tile is committed when some committed identifier names
it. -/
def Committed
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (target : TargetTile) : Prop :=
  ∃ id, P.CommittedId content id ∧ P.targetOf id = target

/-- An unsealed content has not yet made a semantic commitment. -/
def Unresolved
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) : Prop :=
  ¬ P.SealPresent content

/-- A sealed raw content is malformed when it contains no complete valid code.
This diagnostic predicate need not be monotone: adding a missing bit can repair
an arbitrary raw content.  Reachable construction states must separately rule
out this case. -/
def Malformed
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) : Prop :=
  P.SealPresent content ∧ ¬ ∃ id, P.CommittedId content id

/-! ## Uniqueness of positive code certificates -/

/-- The two fixed bit roles make Boolean decoding injective. -/
theorem bitTile_injective
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile) :
    Function.Injective P.bitTile := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact (P.bit0_ne_bit1 hab).elim
  · exact (P.bit0_ne_bit1 hab.symm).elim
  · rfl

/-- Two complete code words in the same single-valued content name the same
identifier.  Cell uniqueness first identifies every Boolean bit, after which
injectivity of the code table identifies the row. -/
theorem codePresent_unique
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {a b : Fin P.targetCount}
    (ha : P.CodePresent content a) (hb : P.CodePresent content b) :
    a = b := by
  apply P.code_injective
  funext i
  apply P.bitTile_injective
  exact Option.some.inj ((ha i).symm.trans (hb i))

/-- The seal adds a completion marker but cannot create ambiguity between two
already complete code words. -/
theorem committedId_unique
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {a b : Fin P.targetCount}
    (ha : P.CommittedId content a) (hb : P.CommittedId content b) :
    a = b :=
  P.codePresent_unique ha.2 hb.2

/-- A raw content cannot commit to two distinct semantic target tiles. -/
theorem committed_target_unique
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {a b : TargetTile}
    (ha : P.Committed content a) (hb : P.Committed content b) :
    a = b := by
  rcases ha with ⟨ida, ha, rfl⟩
  rcases hb with ⟨idb, hb, htarget⟩
  have hid : ida = idb := P.committedId_unique ha hb
  simpa [hid] using htarget

/-! ## Permanence under raw configuration extension -/

/-- A present bit remains the same bit in every content extension. -/
theorem BitPresent.mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {small large : P.Content} {i : Fin P.width} {bit : Bool}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : P.BitPresent small i bit) :
    P.BitPresent large i bit :=
  hsub (P.bitCell i) (P.bitTile bit) h

/-- A complete code word remains complete in every content extension. -/
theorem CodePresent.mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {small large : P.Content} {id : Fin P.targetCount}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : P.CodePresent small id) :
    P.CodePresent large id := by
  intro i
  exact BitPresent.mono P hsub (h i)

/-- The final seal is permanent under content extension. -/
theorem SealPresent.mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {small large : P.Content}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : P.SealPresent small) :
    P.SealPresent large :=
  hsub P.sealCell P.sealTile h

/-- A committed identifier remains committed under arbitrary additions to the
macroblock, including additions at offsets ignored by the decoder. -/
theorem CommittedId.mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {small large : P.Content} {id : Fin P.targetCount}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : P.CommittedId small id) :
    P.CommittedId large id :=
  ⟨SealPresent.mono P hsub h.1, CodePresent.mono P hsub h.2⟩

/-- A semantic commitment remains unchanged under arbitrary content extension. -/
theorem Committed.mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {small large : P.Content} {target : TargetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (h : P.Committed small target) :
    P.Committed large target := by
  rcases h with ⟨id, hid, htarget⟩
  exact ⟨id, CommittedId.mono P hsub hid, htarget⟩

/-! ## Exhaustive raw status -/

/-- Every raw block is either unsealed, contains a committed identifier, or is
sealed without a complete valid code.  Only the middle case is decoded; the
construction-specific invariant will prove the last case unreachable. -/
theorem unresolved_or_committed_or_malformed
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) :
    P.Unresolved content ∨
      (∃ id, P.CommittedId content id) ∨ P.Malformed content := by
  by_cases hseal : P.SealPresent content
  · right
    by_cases hcode : ∃ id, P.CommittedId content id
    · exact Or.inl hcode
    · exact Or.inr ⟨hseal, hcode⟩
  · exact Or.inl hseal

end CommitPattern
end Blocks
end Tile
