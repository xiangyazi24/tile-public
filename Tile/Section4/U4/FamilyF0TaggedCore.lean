/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Frames

@[expose] public section


/-!
Shared frame-zero normalization for the plain String components of R5 F0.

The authoritative source audit shows that TRV, LFT, TDM, and TDN carry no
embedded outer-frame suffix in F0.  They therefore enter the common
`String × Fin 4` alphabet through `FrameAction.tag0`.  DELAY is the sole
exception and keeps its dedicated tagged spelling in `FamilyF0DelayTagged`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilyF0TaggedCore

open Tile.Checker.FiniteSingletonTrace

abbrev FGlue := String × Fin 4

/-- Serialize the normalized frame label exactly as the source does. -/
def render (g : FGlue) : String :=
  if g.2.val = 0 then g.1 else g.1 ++ "@F" ++ toString g.2.val

/-- A component whose source labels all belong to frame zero. -/
def plainTagged (F : Family String) : Family FGlue :=
  F.lift (FrameAction.tag0 String)

theorem render_tag0 (g : String) :
    render (FrameAction.tag0 String g) = g := by
  simp [render, FrameAction.tag0]

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Family.stock_lift (FrameAction.tag0 String) F

/-- Removing the zero frame tag recovers the source component exactly. -/
theorem stock_render_plainTagged_eq (F : Family String) :
    (plainTagged F).stock.image (Tile.ATAM.GlueLift.liftTile render) = F.stock := by
  have hlabel : render ∘ FrameAction.tag0 String = id := by
    funext g
    exact render_tag0 g
  have hcomp :
      Tile.ATAM.GlueLift.liftTile (d := 3) render ∘
          Tile.ATAM.GlueLift.liftTile (d := 3) (FrameAction.tag0 String) =
        (id : PhysicalTile 3 String → PhysicalTile 3 String) := by
    funext t
    funext e
    simp [Function.comp_apply, Tile.ATAM.GlueLift.liftTile_apply, hlabel]
  rw [stock_plainTagged_image, Finset.image_image, hcomp, Finset.image_id]

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

#print axioms render_tag0
#print axioms stock_plainTagged_image
#print axioms stock_render_plainTagged_eq
#print axioms mem_plainTagged_iff

end Tile.Section4.U4.FamilyF0TaggedCore
