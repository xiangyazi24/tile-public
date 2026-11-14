/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Advance

@[expose] public section


/-!
# Nothing can wait

Growing an assembly never takes strength away from a candidate placement.  A
face that met nothing before may now meet a neighbour, and a face that met a
neighbour still meets the same one, so every contribution can only go up and so
can their sum.

The consequence is the one that constrains every staged design.  A tile that
could go in at a cell can still go in at that cell later, for as long as the
cell is free: there is no way to make a tile wait for something that happens
elsewhere.  A tile can be made to wait for its own neighbour -- that is what a
bond is -- and for nothing else.

So a construction in stages has to earn its staging.  Either each tile of a
later stage bonds to something an earlier stage made, in which case it cannot
outrun it, or the stages race, and what one stage was supposed to have written
may not be there when the next reads it.
-/
set_option autoImplicit false
namespace Tile
namespace ATAM
namespace System
open Tile.Geometry

section Monotone
variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}
  {X Y : RawAssembly d PortState} {p : Position d} {t : TileType d PortState}

/-- **A face contributes no less in a bigger assembly.** -/
theorem contribution_mono (hsub : Configuration.IsSubconfiguration X Y)
    (e : Direction d) : contribution law X p t e ≤ contribution law Y p t e := by
  unfold contribution
  cases hx : X (Position.translate e.step p) with
  | none => exact Nat.zero_le _
  | some u =>
    rw [hsub _ _ hx]

/-- **So a placement is no weaker in a bigger assembly.** -/
theorem attachmentStrength_mono (hsub : Configuration.IsSubconfiguration X Y) :
    attachmentStrength law X p t ≤ attachmentStrength law Y p t :=
  Finset.sum_le_sum fun e _ => contribution_mono (law := law) (p := p) (t := t) hsub e

/-- **Nothing can wait.**  A tile that could go in can still go in, for as long
as its cell is free.  Only vacancy is lost by growing, never strength. -/
theorem enabledAt_mono {temperature : ℕ} (hsub : Configuration.IsSubconfiguration X Y)
    (hvac : Configuration.Vacant Y p) (h : EnabledAt temperature law X p t) :
    EnabledAt temperature law Y p t :=
  ⟨hvac, le_trans h.2 (attachmentStrength_mono hsub)⟩

/-- **The same, read the other way**: if a tile cannot go in at a free cell now,
it could not have gone in at any earlier stage either. -/
theorem not_enabledAt_of_later {temperature : ℕ}
    (hsub : Configuration.IsSubconfiguration X Y)
    (hvac : Configuration.Vacant Y p) (h : ¬ EnabledAt temperature law Y p t) :
    ¬ EnabledAt temperature law X p t :=
  fun hx => h (enabledAt_mono hsub hvac hx)

end Monotone

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms contribution_mono
#print axioms attachmentStrength_mono
#print axioms enabledAt_mono
#print axioms not_enabledAt_of_later
end Tile.ATAM.System
