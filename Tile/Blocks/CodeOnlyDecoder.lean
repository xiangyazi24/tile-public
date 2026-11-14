/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.LateCommit

@[expose] public section


/-!
# Code-only decoder (no seal requirement)

A seal-free variant of the `CommitPattern` decoder.  The block is decoded
purely from the bit-cell content: if all bit cells carry a valid one-hot (or
binary) code word, the block resolves to the corresponding target tile.
No seal tile or seal position is inspected.

This matches the paper's intent (S4-41): "before all selected bits exist the
block represents empty; after completion it represents the selected tile."
Completion = all bits present, not a separate seal event.

The `CommitPattern` structure is reused for its bit-cell and code data;
the seal fields are present but irrelevant to this decoder.
-/

namespace Tile
namespace Blocks
namespace CommitPattern

variable {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*}

/-- Search for a complete code word without checking the seal. -/
def codeOnlyId?
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    [DecidableEq SimulatorTile]
    (content : P.Content) : Option (Fin P.targetCount) :=
  Fin.find? fun id => decide (P.CodePresent content id)

theorem codeOnlyId?_sound
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    [DecidableEq SimulatorTile]
    {content : P.Content} {id : Fin P.targetCount}
    (h : P.codeOnlyId? content = some id) :
    P.CodePresent content id :=
  of_decide_eq_true (Fin.eq_true_of_find?_eq_some h)

theorem codeOnlyId?_complete
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    [DecidableEq SimulatorTile]
    {content : P.Content} {id : Fin P.targetCount}
    (h : P.CodePresent content id) :
    P.codeOnlyId? content = some id := by
  cases hfind : P.codeOnlyId? content with
  | none =>
      have hfalse : decide (P.CodePresent content id) = false :=
        Fin.eq_false_of_find?_eq_none hfind id
      have htrue : decide (P.CodePresent content id) = true :=
        decide_eq_true h
      rw [hfalse] at htrue
      contradiction
  | some found =>
      have hfound : P.CodePresent content found :=
        P.codeOnlyId?_sound hfind
      have hsame : found = id :=
        P.codePresent_unique hfound h
      exact congrArg some hsame

theorem codeOnlyId?_eq_some_iff
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    [DecidableEq SimulatorTile]
    {content : P.Content} {id : Fin P.targetCount} :
    P.codeOnlyId? content = some id ↔ P.CodePresent content id :=
  ⟨P.codeOnlyId?_sound, P.codeOnlyId?_complete⟩

/-- Decode a block from code completeness only, ignoring the seal. -/
def codeOnlyDecode
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    [DecidableEq SimulatorTile]
    (content : P.Content) : Option TargetTile :=
  (P.codeOnlyId? content).map P.targetOf

/-- Code-only decode is monotone: once a block resolves, adding more content
does not change the answer.  This follows from code uniqueness and the fact
that occupied cells stay occupied. -/
theorem codeOnlyDecode_mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    [DecidableEq SimulatorTile]
    {before after : P.Content}
    (hsub : ∀ p t, before p = some t → after p = some t)
    {target : TargetTile}
    (hbefore : P.codeOnlyDecode before = some target) :
    P.codeOnlyDecode after = some target := by
  rw [codeOnlyDecode, Option.map_eq_some_iff] at hbefore ⊢
  rcases hbefore with ⟨id, hid, rfl⟩
  exact ⟨id, P.codeOnlyId?_complete (fun i =>
    hsub _ _ (P.codeOnlyId?_sound hid i)), rfl⟩

#check @codeOnlyId?
#check @codeOnlyDecode
#check @codeOnlyDecode_mono

#print axioms codeOnlyId?_sound
#print axioms codeOnlyId?_complete
#print axioms codeOnlyDecode_mono

end CommitPattern
end Blocks
end Tile
