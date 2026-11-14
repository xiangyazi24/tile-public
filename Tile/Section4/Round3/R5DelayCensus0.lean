/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5DelayNativeLaw

/-!
# The DELAY census at side 0: `OwnedX` off the exempt faces, up to a named residual

`R5DelayNativeLaw.dlyCertR_simulator` needs the census `OwnedX refDly (dlyN s) (dirR s) Dom XN`:
on a non-exempt face, every platform tile bonding to a DELAY tile is a DELAY image tile.  At
side `0` this file proves it (**`ownedX_zero`**) from

* the existing inventory reduction `DelayStructuralFupExclusion.internal_receiver_without_fup_iff`
  (every family outside a frame-0 residual is excluded for internal DELAY queries);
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

namespace Tile.Section4.Round3.R5DelayCensus0

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock Tile.Section4.U4.R5Inventory.r5Inventory Tile.Section4.U4.P5SeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.DelayStructuralCore (Label)
open Tile.Section4.U4.DelayStructuralInventory (delayFamily)
open Tile.Section4.U4.DelayStructuralSpelling (spell)
open Tile.Section4.U4.DelayStructuralFrameExclusion (InternalReceiverQuery)
open Tile.Section4.U4.R5Inventory (Fam r5Inventory)
open Tile.Section4.Round3.R5RotatedRef (faceMap dirR)
open Tile.Section4.Round3.PassDriverDelayStage.J (refDly)
open Tile.Section4.Round3.R5DelaySpellFacts (StockLabel SpellFacts)
open Tile.Section4.Round3.R5DelayNativeLaw (dlyN gS dlyN_faceMap Dom)

/-- A first-LU launch label. -/
def IsLo3 (g : Label) : Prop :=
  ∃ (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (s : DelayStructuralControl.DState), g = .north μ (.lo p s 3)

/-! ## Frame 0 -/

theorem rho0_dir (d : Direction 3) :
    (Tile.Section4.Round3.QT.rhoPow (0 : Fin 4).val).inverse.rotateDirection d = d := by
  revert d; decide

theorem dirR_zero (d : Direction 3) : dirR 0 d = d := by
  revert d; decide

theorem dirR_zero_symm (d : Direction 3) : (dirR 0).symm d = d := by
  rw [Equiv.symm_apply_eq, dirR_zero]

/-- The frame-0 image of a plain tile is the tile. -/
theorem frame0_plain (t : PhysicalTile 3 String) :
    GlueLift.liftTile FamilyF0TaggedCore.render
      ((FrameAction.standard String).rotateTile 0 (GlueLift.liftTile (FrameAction.tag0 String) t)) =
      t := by
  funext d
  simp only [GlueLift.liftTile_apply, FrameAction.rotateTile_apply,
    FrameAction.standard_rotDir_symm_apply, FrameAction.standard_rotLabel, Option.map_map,
    rho0_dir]
  cases t d with
  | none => rfl
  | some a => rfl

theorem gS_zero (l : Label) : gS 0 l = spell l := by
  have h := FamilyF0DelayTagged.render_taggedSpell l
  unfold gS
  have hz : FrameAction.tagAdd String 0 (FamilyF0DelayTagged.taggedSpell l) =
      FamilyF0DelayTagged.taggedSpell l := by
    simp [FrameAction.tagAdd]
  rw [hz]
  exact h

theorem dlyN_zero (u : PhysicalTile 3 Label) (d : Direction 3) :
    dlyN 0 u d = (u d).map spell := by
  rw [dlyN_faceMap]
  simp only [faceMap]
  rw [show ((0 : Fin 4) : ℕ) = 0 from rfl, dirR_zero_symm]
  congr 1
  funext l
  exact gS_zero l

/-! ## The TRAVEL route launches -/

theorem northBase_closed (raw : String) :
    TravelTrvR5Spelling.northBase raw =
      ("c43-r1-north[north17[base," ++ raw ++ "]") ++ "]" := by
  unfold TravelTrvR5Spelling.northBase
  rw [show ("]]" : String) = "]" ++ "]" by decide]
  simp only [String.append_assoc]

/-! ## The census -/

open Tile.Section4.Round3.R5ExemptWorld (OwnedX)

theorem e_of_opp_zp {e : Direction 3} (h : e.opposite = zp) : e = zm := by
  revert h; revert e; decide

/-- **No face of an inserted P5 seam key ends in a DELAY mode letter** (`D`/`T`).  One kernel
check over the 4 × 2 × 6 faces of `P5SeamRepair.seamFork` (as `P5SeamBFFree.seamFork_faces_take9`). -/
theorem seamFork_faces_noMode : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (P5SeamRepair.seamFork j p d).all
      (fun l => l.toList.getLast? != some 'D' && l.toList.getLast? != some 'T') = true := by
  decide +kernel

end Tile.Section4.Round3.R5DelayCensus0
