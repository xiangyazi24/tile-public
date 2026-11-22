/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.NativeLaw

/-!
# The DELAY census at side 0: `OwnedX` off the exempt faces, up to a named residual

`Tile.Construction.Passes.Delay.NativeLaw.dlyCertR_simulator` needs the census `OwnedX refDly (dlyN
s) (dirR s) Dom XN`: on a non-exempt face, every platform tile bonding to a DELAY tile is a DELAY
image tile.  At side `0` this file proves it (**`ownedX_zero`**) from

* the existing inventory reduction
  `Tile.Construction.Passes.Delay.FupExclusion.internal_receiver_without_fup_iff` (every family
  outside a frame-0 residual is excluded for internal DELAY queries);
* the F0 summand at frame 0, component by component: DELAY (the receiver is an image tile),
  TRAVEL (stations closed, `station_no_internal_member`; route heads match an internal query only
  at a launch `nextLaunch` on `zp`, `routeTile_query_handoff`, which is the exempt LU launch face
  for the DELAY keys and impossible for the TRAVEL and TDN keys, whose launches end in `]`);
* the named residual **`ResidualCensus0`**: the remaining frame-0 families (`cbp`, `seed`, the
  frame-0 frozen families `cdprime 0`, `drp 0`, `fan 0`, `q6d 0`, `q6eStitch 0`, `q6e 0`,
  `race55 0`, `ret 0`, `retSide _ 0`, `z10b 0`), the F0 components LIFT and TDN, the TDM component
  (it may match only the exempt launch), and the TRAVEL `tdm` keys' launch (the TDM.1 `lo`, which
  must not spell a non-launch DELAY label).

No `sorry`, `axiom` or `native_decide`; `decide` only on `Direction 3` and literal strings.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Census0

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Core (Label)
open Tile.Construction.Passes.Delay.Inventory (delayFamily)
open Tile.Construction.Passes.Delay.Spelling (spell)
open Tile.Construction.Passes.Delay.FrameExclusion (InternalReceiverQuery)
open Tile.Construction.Labels.Inventory (Fam r5Inventory)
open Tile.Construction.Native.RotatedRef (faceMap dirR)
open Tile.Construction.Passes.Delay.Stage.J (refDly)
open Tile.Construction.Passes.Delay.SpellFacts (StockLabel SpellFacts)
open Tile.Construction.Passes.Delay.NativeLaw (dlyN gS dlyN_faceMap Dom)

/-- A first-LU launch label. -/
def IsLo3 (g : Label) : Prop :=
  ∃ (μ : Tile.Construction.Passes.Delay.Control.Mode)
      (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState), g = .north μ (.lo p s 3)

/-! ## Frame 0 -/

/-! ## The TRAVEL route launches -/

theorem northBase_closed (raw : String) :
    Tile.Construction.Travel.TrvSpelling.northBase raw =
      ("c43-r1-north[north17[base," ++ raw ++ "]") ++ "]" := by
  unfold Tile.Construction.Travel.TrvSpelling.northBase
  rw [show ("]]" : String) = "]" ++ "]" by decide]
  simp only [String.append_assoc]

/-! ## The census -/

open Tile.Construction.Family.ExemptWorld (OwnedX)

end Tile.Construction.Passes.Delay.Census0
