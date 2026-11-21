/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Frames

@[expose] public section


/-!
Shared frame-zero normalization for the plain String components of R5 F0.

The authoritative source audit shows that TRV, LFT, TDM, and TDN carry no
embedded outer-frame suffix in F0.  They therefore enter the common
`String × Fin 4` alphabet through `FrameAction.tag0`.  DELAY is the sole
exception and keeps its dedicated tagged spelling in `Tile.Construction.Family.F0DelayTagged`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

abbrev FGlue := String × Fin 4

/-- Serialize the normalized frame label exactly as the source does. -/
def render (g : FGlue) : String :=
  if g.2.val = 0 then g.1 else g.1 ++ "@F" ++ toString g.2.val

/-- A component whose source labels all belong to frame zero. -/
def plainTagged (F : Family String) : Family FGlue :=
  F.lift (FrameAction.tag0 String)

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

#print axioms stock_plainTagged_image
#print axioms mem_plainTagged_iff

end Tile.Construction.Family.F0TaggedCore
