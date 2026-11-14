/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.TileType
public import Tile.Assembly.GridConfiguration
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-!
# Local aTAM attachment strength

The paper defines one-step production globally by stable one-tile extension
(Section 2.2, paper p. 10).  This module first defines the finite local sum
used to characterize such a step later. Mismatching or absent neighbors
contribute zero; every direction is inspected, and several sides may
contribute to one atomic placement.
-/

namespace Tile
namespace ATAM

/-- Raw grid placements of fixed-orientation tile types. -/
abbrev RawAssembly (d : ℕ) (PortState : Type*) :=
  Configuration (Geometry.Position d) (TileType d PortState)

/-- Contribution of one candidate direction from the currently occupied
neighbor, or zero when that neighbor is absent. -/
def contribution {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : ℕ :=
  match assembly (Geometry.Position.translate e.step p) with
  | none => 0
  | some neighbor => bondStrength law tile neighbor e

/-- Total strength initially formed by a candidate placement. -/
def attachmentStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : ℕ :=
  ∑ e, contribution law assembly p tile e

/-- The local threshold test, kept distinct from the paper-facing global
stable-extension definition. -/
def EnabledAt {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  Configuration.Vacant assembly p ∧
    temperature ≤ attachmentStrength law assembly p tile

/-- One direction contributes positive matching strength. -/
def SupportingSide {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
  0 < contribution law assembly p tile e

/-- One direction alone reaches the system threshold. -/
def SingleSideSufficient {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  ∃ e, temperature ≤ contribution law assembly p tile e

/-- Vacancy and one threshold-sufficient side imply the complete finite-sum
attachment test.  This is the path-growth kernel at arbitrary temperature. -/
theorem enabledAt_of_singleSideSufficient {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState}
    (hfree : Configuration.Vacant assembly p)
    (hside : SingleSideSufficient temperature law assembly p tile) :
    EnabledAt temperature law assembly p tile := by
  rcases hside with ⟨direction, hdirection⟩
  refine ⟨hfree, hdirection.trans ?_⟩
  unfold attachmentStrength
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ direction)

/-- An enabled event genuinely requires the combined contribution of multiple
sides. This semantic notion is distinct from the numeric paper convention
`temperature = 1`. -/
def CooperativeEvent {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  EnabledAt temperature law assembly p tile ∧
    ¬SingleSideSufficient temperature law assembly p tile

/-- Translating the whole neighborhood does not change one side's
contribution. -/
theorem contribution_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    contribution law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile e =
      contribution law assembly p tile e := by
  unfold contribution
  rw [Geometry.Position.translate_commute e.step v p]
  rw [Configuration.translate_apply]

/-- Immutable extension can only add new nonnegative local contributions. -/
theorem contribution_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    contribution law small p tile e ≤ contribution law large p tile e := by
  unfold contribution
  cases hsmall : small (Geometry.Position.translate e.step p) with
  | none => simp
  | some neighbor =>
      have hlarge : large (Geometry.Position.translate e.step p) = some neighbor :=
        hsub _ neighbor hsmall
      simp [hlarge]

/-- Total attachment strength is monotone under immutable extension. -/
theorem attachmentStrength_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    attachmentStrength law small p tile ≤
      attachmentStrength law large p tile := by
  unfold attachmentStrength
  exact Finset.sum_le_sum fun e _ => contribution_mono hsub p tile e

/-- An enabled placement remains enabled in every extension that leaves its
target cell vacant. -/
theorem EnabledAt.mono {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law small p tile)
    (hsub : Configuration.IsSubconfiguration small large)
    (hfree : Configuration.Vacant large p) :
    EnabledAt temperature law large p tile :=
  ⟨hfree, henabled.2.trans (attachmentStrength_mono hsub p tile)⟩

/-- Enabledness transfers when every individual directional contribution is
preserved or increased.  Unlike `EnabledAt.mono`, this lemma does not require
the whole source configuration to survive; it is the local arithmetic kernel
used by window splicing. -/
theorem EnabledAt.of_contribution_le {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {source target : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law source p tile)
    (hfree : Configuration.Vacant target p)
    (hcontribution : ∀ direction,
      contribution law source p tile direction ≤
        contribution law target p tile direction) :
    EnabledAt temperature law target p tile := by
  refine ⟨hfree, henabled.2.trans ?_⟩
  unfold attachmentStrength
  exact Finset.sum_le_sum fun direction _ => hcontribution direction

/-- Total local attachment strength is translation invariant. -/
theorem attachmentStrength_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState) :
    attachmentStrength law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile =
      attachmentStrength law assembly p tile := by
  unfold attachmentStrength
  apply Finset.sum_congr rfl
  intro e _
  exact contribution_translate law assembly v p tile e

/-- The complete local threshold test is translation invariant when the
assembly and candidate position move together. -/
theorem enabledAt_translate_iff {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (v p : Geometry.Position d)
    (tile : TileType d PortState) :
    EnabledAt temperature law (assembly.translate v)
        (Geometry.Position.translate v p) tile ↔
      EnabledAt temperature law assembly p tile := by
  unfold EnabledAt Configuration.Vacant
  rw [Configuration.translate_apply,
    attachmentStrength_translate law assembly v p tile]

/-- A finite sum of nonnegative side strengths is positive exactly when some
side is positive. -/
theorem attachmentStrength_pos_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    0 < attachmentStrength law assembly p tile ↔
      ∃ e, SupportingSide law assembly p tile e := by
  classical
  unfold attachmentStrength SupportingSide
  simpa using
    (Finset.sum_pos_iff_of_nonneg
      (s := Finset.univ)
      (f := fun e => contribution law assembly p tile e)
      (fun _ _ => Nat.zero_le _))

/-- At temperature one, the local threshold test is equivalent to vacancy plus
one positive supporting side. Multiple sides may still bond simultaneously. -/
theorem enabledAt_one_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    EnabledAt 1 law assembly p tile ↔
      Configuration.Vacant assembly p ∧
        ∃ e, SupportingSide law assembly p tile e := by
  unfold EnabledAt
  rw [show 1 ≤ attachmentStrength law assembly p tile ↔
      0 < attachmentStrength law assembly p tile by omega]
  rw [attachmentStrength_pos_iff]

/-- No temperature-one event is cooperative: a positive summand already
reaches threshold one. -/
theorem not_cooperativeEvent_one {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    ¬CooperativeEvent 1 law assembly p tile := by
  rintro ⟨henabled, hnside⟩
  rcases (enabledAt_one_iff law assembly p tile).mp henabled with
    ⟨_, e, he⟩
  apply hnside
  unfold SupportingSide at he
  exact ⟨e, by omega⟩

end ATAM
end Tile
