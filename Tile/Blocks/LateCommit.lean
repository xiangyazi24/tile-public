/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.CommitPattern
public import Tile.Blocks.Representation
public import Batteries.Data.Fin.Lemmas

@[expose] public section


/-!
# Executable late-commit macroblock decoding

This module turns a `CommitPattern` into a total, finite search and then into a
valid macroblock representation.  The decoder returns a target tile only after
finding a complete binary word together with its seal.  The proof of
representation validity uses only preservation of those positive cell facts;
it is independent of reachability and of any particular tile system.
-/

namespace Tile
namespace Blocks
namespace CommitPattern

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

/-- A single fixed-cell bit certificate is decidable by comparing simulator
tile values. -/
instance instDecidableBitPresent
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (i : Fin P.width) (bit : Bool) :
    Decidable (P.BitPresent content i bit) := by
  unfold BitPresent
  infer_instance

/-- Completeness of the finite offset index supplies an executable decision
procedure for a whole code word. -/
instance instDecidableCodePresent
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (id : Fin P.targetCount) :
    Decidable (P.CodePresent content id) :=
  Fintype.decidableForallFintype

/-- The fixed seal-cell certificate is decidable by simulator-tile equality. -/
instance instDecidableSealPresent
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) : Decidable (P.SealPresent content) := by
  unfold SealPresent
  infer_instance

/-- Committed identifiers are decidable because the code width is finite and
each required tile equality is decidable. -/
instance instDecidableCommittedId
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) (id : Fin P.targetCount) :
    Decidable (P.CommittedId content id) := by
  by_cases hseal : P.SealPresent content
  · by_cases hcode : P.CodePresent content id
    · exact isTrue ⟨hseal, hcode⟩
    · exact isFalse fun h => hcode h.2
  · exact isFalse fun h => hseal h.1

/-- Search the finite target-identifier range for a complete sealed code.  The
search is executable and contains no proof-selected program data. -/
def committedId?
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) : Option (Fin P.targetCount) :=
  Fin.find? fun id => decide (P.CommittedId content id)

/-! ## Correctness of the finite search -/

/-- Every identifier returned by the checked search has a complete sealed
code in the inspected content. -/
theorem committedId?_sound
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {id : Fin P.targetCount}
    (h : P.committedId? content = some id) :
    P.CommittedId content id := by
  exact of_decide_eq_true (Fin.eq_true_of_find?_eq_some h)

/-- Every committed identifier is returned by the checked search.  Although
`Fin.find?` chooses the first matching row, raw code uniqueness proves that
this row is the supplied identifier. -/
theorem committedId?_complete
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {id : Fin P.targetCount}
    (h : P.CommittedId content id) :
    P.committedId? content = some id := by
  cases hfind : P.committedId? content with
  | none =>
      have hfalse : decide (P.CommittedId content id) = false :=
        Fin.eq_false_of_find?_eq_none hfind id
      have htrue : decide (P.CommittedId content id) = true :=
        decide_eq_true h
      rw [hfalse] at htrue
      contradiction
  | some found =>
      have hfound : P.CommittedId content found :=
        P.committedId?_sound hfind
      have hsame : found = id := P.committedId_unique hfound h
      exact congrArg some hsame

/-- Search failure is equivalent to absence of every committed identifier. -/
theorem committedId?_eq_none_iff
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} :
    P.committedId? content = none ↔
      ∀ id, ¬ P.CommittedId content id := by
  constructor
  · intro hnone id hid
    have hfalse : decide (P.CommittedId content id) = false :=
      Fin.eq_false_of_find?_eq_none hnone id
    have htrue : decide (P.CommittedId content id) = true :=
      decide_eq_true hid
    rw [hfalse] at htrue
    contradiction
  · intro hnone
    apply Fin.find?_eq_none_iff.mpr
    intro id
    exact decide_eq_false (hnone id)

/-- Exact pointwise specification of successful checked lookup. -/
@[simp]
theorem committedId?_eq_some_iff
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {id : Fin P.targetCount} :
    P.committedId? content = some id ↔ P.CommittedId content id :=
  ⟨P.committedId?_sound, P.committedId?_complete⟩

/-! ## Decoder and monotonicity -/

/-- Decode a block by mapping its unique checked committed identifier to the
corresponding target tile.  Unsealed and malformed contents decode to `none`. -/
def decode
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) : Option TargetTile :=
  (P.committedId? content).map P.targetOf

/-- A target tile is decoded exactly when a complete sealed identifier names
that tile. -/
@[simp]
theorem decode_eq_some_iff
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {target : TargetTile} :
    P.decode content = some target ↔
      ∃ id, P.CommittedId content id ∧ P.targetOf id = target := by
  constructor
  · intro hdecode
    unfold decode at hdecode
    cases hfind : P.committedId? content with
    | none => simp [hfind] at hdecode
    | some id =>
        simp only [hfind, Option.map_some, Option.some.injEq] at hdecode
        exact ⟨id, P.committedId?_sound hfind, hdecode⟩
  · rintro ⟨id, hid, rfl⟩
    unfold decode
    rw [P.committedId?_complete hid]
    rfl

/-- An unsealed content has no decoded target tile. -/
theorem decode_eq_none_of_unresolved
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} (h : P.Unresolved content) :
    P.decode content = none := by
  unfold decode
  rw [P.committedId?_eq_none_iff.mpr]
  · rfl
  · intro id hid
    exact h hid.1

/-- A sealed content without a complete valid code has no decoded target tile. -/
theorem decode_eq_none_of_malformed
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} (h : P.Malformed content) :
    P.decode content = none := by
  unfold decode
  rw [P.committedId?_eq_none_iff.mpr]
  · rfl
  · exact fun id hid => h.2 ⟨id, hid⟩

/-- A complete sealed identifier decodes to its tabled target tile. -/
theorem decode_eq_some_of_committedId
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {content : P.Content} {id : Fin P.targetCount}
    (h : P.CommittedId content id) :
    P.decode content = some (P.targetOf id) := by
  exact P.decode_eq_some_iff.mpr ⟨id, h, rfl⟩

/-- Once the decoder returns a target tile, every raw content extension returns
the same tile.  The argument preserves the positive code certificate and does
not appeal to construction reachability. -/
theorem decode_mono
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    {small large : P.Content} {target : TargetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hdecode : P.decode small = some target) :
    P.decode large = some target := by
  rw [P.decode_eq_some_iff] at hdecode ⊢
  rcases hdecode with ⟨id, hid, htarget⟩
  exact ⟨id, CommittedId.mono P hsub hid, htarget⟩

/-- The checked late-commit decoder as a dimension-independent valid
macroblock representation. -/
def toRepresentation
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (targetDim : ℕ) :
    Representation simulatorDim targetDim scale SimulatorTile TargetTile where
  decode := P.decode
  valid := P.decode_mono

@[simp]
theorem toRepresentation_decode
    (P : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : P.Content) :
    (P.toRepresentation targetDim).decode content = P.decode content := rfl

end CommitPattern
end Blocks
end Tile
