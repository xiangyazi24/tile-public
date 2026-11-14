/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.AttachmentMonotone

/-!
# A tile anchored on one face cannot outrun it

`enabledAt_mono` says nothing can wait: a tile that can go in can still go in
later, so no tile can be made to hold back for something that happens elsewhere.
The one thing a tile can be made to wait for is a neighbour of its own, and this
file says what that costs and what it buys.

A tile is *anchored* on a face when every other face of it contributes nothing --
because it is blank, or because its glue has strength zero.  Such a tile carries
no information in from anywhere except that face, and in exchange it cannot
attach at all unless a neighbour is there on that face, with a bond that reaches
the threshold.

That is the whole of staging at temperature one.  A stock all of whose tiles are
anchored on faces that only the previous stage can supply cannot run before the
previous stage; a stock with a second live face can, and will.
-/
set_option autoImplicit false
namespace Tile
namespace ATAM
namespace System
open Tile.Geometry

section Anchored
variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}
  {X : RawAssembly d PortState} {p : Position d} {t : TileType d PortState}
  {e₀ : Direction d}

/-- A face that bonds with nothing contributes nothing. -/
theorem contribution_of_zero_bond {e : Direction d}
    (h : ∀ u : TileType d PortState, bondStrength law t u e = 0) :
    contribution law X p t e = 0 := by
  unfold contribution
  cases hx : X (Position.translate e.step p) with
  | none => rfl
  | some u => exact h u

/-- **An anchored tile's whole strength is its anchor.** -/
theorem attachmentStrength_of_anchored
    (hlone : ∀ e, e ≠ e₀ → contribution law X p t e = 0) :
    attachmentStrength law X p t = contribution law X p t e₀ := by
  unfold attachmentStrength
  exact Finset.sum_eq_single e₀ (fun e _ he => hlone e he)
    (fun h => absurd (Finset.mem_univ _) h)

/-- **An anchored tile cannot attach with nothing on its anchor.**  This is the
half that makes staging possible: a stock anchored on what it reads cannot run
ahead of it. -/
theorem not_enabled_of_empty_anchor {temperature : ℕ} (hpos : 0 < temperature)
    (hlone : ∀ e, e ≠ e₀ → contribution law X p t e = 0)
    (hempty : X (Position.translate e₀.step p) = none) :
    ¬ EnabledAt temperature law X p t := by
  rintro ⟨-, hstrength⟩
  rw [attachmentStrength_of_anchored hlone] at hstrength
  unfold contribution at hstrength
  rw [hempty] at hstrength
  have hz : temperature ≤ 0 := hstrength
  omega

/-- **And where an anchored tile does attach, its anchor is there**, bonded. -/
theorem anchor_present_of_enabled {temperature : ℕ} (hpos : 0 < temperature)
    (hlone : ∀ e, e ≠ e₀ → contribution law X p t e = 0)
    (h : EnabledAt temperature law X p t) :
    ∃ u, X (Position.translate e₀.step p) = some u ∧
      temperature ≤ bondStrength law t u e₀ := by
  obtain ⟨-, hstrength⟩ := h
  rw [attachmentStrength_of_anchored hlone] at hstrength
  unfold contribution at hstrength
  cases hx : X (Position.translate e₀.step p) with
  | none =>
    rw [hx] at hstrength
    have hz : temperature ≤ 0 := hstrength
    omega
  | some u =>
    refine ⟨u, rfl, ?_⟩
    rw [hx] at hstrength
    exact hstrength

end Anchored

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms contribution_of_zero_bond
#print axioms attachmentStrength_of_anchored
#print axioms not_enabled_of_empty_anchor
#print axioms anchor_present_of_enabled
end Tile.ATAM.System
