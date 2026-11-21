/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.LocalAttachment

/-!
# Strength across an erasure

A projection from one layer of a construction to the layer below erases the
tiles the upper layer added and keeps the rest.  A candidate placement made of
glues the erased tiles cannot answer therefore has the same strength in both
layers, so an enabledness fact proved downstairs transports upstairs.

This is the arithmetic half of that argument, stated once for any two assemblies
one of which is contained in the other.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Geometry

variable {d : ℕ} {PortState : Type*}

/-- **Erasing tiles that bind nothing does not change the strength.** -/
theorem attachmentStrength_erase {law : Model.InteractionLaw PortState}
    {A B : RawAssembly d PortState} {p : Geometry.Position d} {t : TileType d PortState}
    (hsub : ∀ (x : Geometry.Position d) (w : TileType d PortState), B x = some w → A x = some w)
    (hzero : ∀ (e : Geometry.Direction d) (w : TileType d PortState),
      A (Geometry.Position.translate e.step p) = some w →
      B (Geometry.Position.translate e.step p) = none → bondStrength law t w e = 0) :
    attachmentStrength law A p t = attachmentStrength law B p t := by
  unfold attachmentStrength
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold contribution
  cases hB : B (Geometry.Position.translate e.step p) with
  | some w => rw [hsub _ w hB]
  | none =>
    cases hA : A (Geometry.Position.translate e.step p) with
    | none => rfl
    | some w => exact hzero e w hA hB

/-- **Enabledness transports across an erasure.**  If the candidate is not
enabled downstairs it is not enabled upstairs either. -/
theorem enabledAt_of_erase {τ : ℕ} {law : Model.InteractionLaw PortState}
    {A B : RawAssembly d PortState} {p : Geometry.Position d} {t : TileType d PortState}
    (hsub : ∀ (x : Geometry.Position d) (w : TileType d PortState), B x = some w → A x = some w)
    (hzero : ∀ (e : Geometry.Direction d) (w : TileType d PortState),
      A (Geometry.Position.translate e.step p) = some w →
      B (Geometry.Position.translate e.step p) = none → bondStrength law t w e = 0)
    (hvac : A p = none) (h : EnabledAt τ law A p t) : EnabledAt τ law B p t := by
  obtain ⟨-, hstr⟩ := h
  refine ⟨?_, ?_⟩
  · cases hB : B p with
    | none => exact hB
    | some w =>
      rw [hsub _ w hB] at hvac
      exact absurd hvac (Option.some_ne_none w)
  · rwa [attachmentStrength_erase hsub hzero] at hstr

end ATAM
end Tile

namespace Tile.ATAM
#print axioms attachmentStrength_erase
#print axioms enabledAt_of_erase
end Tile.ATAM
