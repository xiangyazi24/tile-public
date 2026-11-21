/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitFamily
import Tile.Blocks.LateCommit

/-!
# One-layout commit patterns as finite commit families

This compatibility layer embeds the existing `CommitPattern` API into the
additive multi-layout abstraction.  Existing late-commit clients need not be
rewritten while Section 4 builds a shared root/runtime family.
-/

set_option autoImplicit false

namespace Tile.Blocks
namespace CommitPattern

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]

/-- An existing one-layout pattern is the `Unit` specialization of a finite
commit family. -/
def toCommitFamily
    (pattern : CommitPattern simulatorDim scale SimulatorTile TargetTile) :
    CommitFamily Unit simulatorDim scale SimulatorTile TargetTile where
  targetCount := pattern.targetCount
  width := pattern.width
  targetOf := pattern.targetOf
  code := pattern.code
  code_injective := pattern.code_injective
  requiredBit := fun _layout id index => some (pattern.code id index)
  pairAllowed := fun _layout _id => true
  layout _ :=
    { bitCell := pattern.bitCell
      bitCell_injective := pattern.bitCell_injective
      bitTile := pattern.bitTile
      bitTile_injective := pattern.bitTile_injective
      sealCell := pattern.sealCell
      sealTiles := {pattern.sealTile}
      sealTiles_nonempty := by simp }
  layouts := [()]
  layout_mem := by intro layout; cases layout; simp
  cross_layout_id_unique := by
    intro content left right a b _haSeal _haAllowed haCode
      _hbSeal _hbAllowed hbCode
    cases left
    cases right
    apply pattern.codePresent_unique
    · intro index
      exact haCode index (pattern.code a index) rfl
    · intro index
      exact hbCode index (pattern.code b index) rfl

@[simp]
theorem toCommitFamily_codePresent
    (pattern : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : pattern.Content) (id : Fin pattern.targetCount) :
    (pattern.toCommitFamily.CodePresent content () id) ↔
      pattern.CodePresent content id := by
  constructor
  · intro h index
    exact h.2 index (pattern.code id index) rfl
  · intro h
    refine ⟨rfl, ?_⟩
    intro index bit hbit
    have heq : pattern.code id index = bit := Option.some.inj hbit
    rw [← heq]
    exact h index

@[simp]
theorem toCommitFamily_sealPresent
    (pattern : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : pattern.Content) :
    pattern.toCommitFamily.SealPresent content () ↔
      pattern.SealPresent content := by
  constructor
  · rintro ⟨sealValue, hseal, hvalue⟩
    change sealValue ∈ ({pattern.sealTile} : Finset SimulatorTile) at hseal
    have heq : sealValue = pattern.sealTile :=
      Finset.mem_singleton.mp hseal
    subst sealValue
    exact hvalue
  · intro h
    refine ⟨pattern.sealTile, ?_, h⟩
    exact Finset.mem_singleton_self pattern.sealTile

@[simp]
theorem toCommitFamily_committedId
    (pattern : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : pattern.Content) (id : Fin pattern.targetCount) :
    pattern.toCommitFamily.CommittedId content () id ↔
      pattern.CommittedId content id := by
  unfold CommitFamily.CommittedId CommitPattern.CommittedId
  constructor
  · rintro ⟨hseal, hcode⟩
    exact ⟨(toCommitFamily_sealPresent pattern content).mp hseal,
      (toCommitFamily_codePresent pattern content id).mp hcode⟩
  · rintro ⟨hseal, hcode⟩
    exact ⟨(toCommitFamily_sealPresent pattern content).mpr hseal,
      (toCommitFamily_codePresent pattern content id).mpr hcode⟩

/-- The compatibility family computes exactly the existing late-commit
decoder. -/
theorem toCommitFamily_decode
    (pattern : CommitPattern simulatorDim scale SimulatorTile TargetTile)
    (content : pattern.Content) :
    pattern.toCommitFamily.decode content = pattern.decode content := by
  apply Option.ext
  intro target
  rw [CommitFamily.decode_eq_some_iff, CommitPattern.decode_eq_some_iff]
  constructor
  · rintro ⟨layout, id, hid, htarget⟩
    cases layout
    exact ⟨id, (toCommitFamily_committedId pattern content id).mp hid, htarget⟩
  · rintro ⟨id, hid, htarget⟩
    exact ⟨(), id, (toCommitFamily_committedId pattern content id).mpr hid,
      htarget⟩

end CommitPattern
end Tile.Blocks
