/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Locality

@[expose] public section


/-!
# Candidate-specific attachment locality

`SameAttachmentView` compares complete neighboring tile values.  Consumer
proofs often need less: the target vacancy and the scalar contribution seen by
one fixed candidate on each face.  This module records exactly that weaker,
sound interface.
-/

set_option autoImplicit false

namespace Tile.ATAM

/-- Two assemblies give one candidate the same attachment computation at a
target, without requiring their neighboring tile values to be equal. -/
structure SameCandidateContributionView
    {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (small large : RawAssembly d PortState)
    (p : Geometry.Position d)
    (tile : TileType d PortState) : Prop where
  vacant : Configuration.Vacant small p ↔ Configuration.Vacant large p
  contribution : ∀ direction : Geometry.Direction d,
    ATAM.contribution law small p tile direction =
      ATAM.contribution law large p tile direction

/-- Short public name for the same candidate-specific observation. -/
abbrev SameCandidateFaceView
    {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (small large : RawAssembly d PortState)
    (p : Geometry.Position d)
    (tile : TileType d PortState) : Prop :=
  SameCandidateContributionView law small large p tile

/-- Equality of the candidate-specific face contributions gives equality of
the total attachment strength. -/
theorem attachmentStrength_eq_of_sameCandidateContributionView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d}
    {tile : TileType d PortState}
    (h : SameCandidateContributionView law small large p tile) :
    attachmentStrength law small p tile =
      attachmentStrength law large p tile := by
  unfold attachmentStrength
  apply Finset.sum_congr rfl
  intro direction _
  exact h.contribution direction

/-- Enabledness of the fixed candidate is invariant under its contribution
view. -/
theorem enabledAt_iff_of_sameCandidateContributionView
    {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d}
    {tile : TileType d PortState}
    (h : SameCandidateContributionView law small large p tile) :
    EnabledAt temperature law small p tile ↔
      EnabledAt temperature law large p tile := by
  unfold EnabledAt
  rw [h.vacant,
    attachmentStrength_eq_of_sameCandidateContributionView h]

/-- Enabledness transport in the shorter public spelling. -/
theorem enabledAt_iff_of_sameCandidateFaceView
    {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d}
    {tile : TileType d PortState}
    (h : SameCandidateFaceView law small large p tile) :
    EnabledAt temperature law small p tile ↔
      EnabledAt temperature law large p tile :=
  enabledAt_iff_of_sameCandidateContributionView h

/-- Complete attachment-view equality implies the weaker view for every
candidate. -/
theorem SameAttachmentView.sameCandidateContributionView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) :
    SameCandidateContributionView law small large p tile where
  vacant := by
    unfold Configuration.Vacant
    rw [h.center]
  contribution := contribution_eq_of_sameAttachmentView h tile

#print axioms attachmentStrength_eq_of_sameCandidateContributionView
#print axioms enabledAt_iff_of_sameCandidateContributionView
#print axioms enabledAt_iff_of_sameCandidateFaceView
#print axioms SameAttachmentView.sameCandidateContributionView

end Tile.ATAM
