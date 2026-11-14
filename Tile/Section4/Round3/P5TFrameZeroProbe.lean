/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TSpellReflect
public import Tile.Section4.Round3.Q6StructuralProbeFamily

@[expose] public section


/-!
# Frame-zero PROBE receiver fibres

The source station family is formed from typed structural station tiles and then spelled.
Injectivity of the complete PROBE label spelling reflects every queried String port to
its typed port, so the exact String receiver fibre is the image of the typed fibre.
This statement concerns the unrepaired `stringFamily` at frame zero.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TFrameZeroProbe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.Q6StructuralProbeFamily

/-- Every queried PROBE String port has exactly the spelled typed receiver fibre. -/
theorem probe_string_fibre (e : Direction 3) (l : Label) :
    stringFamily.fibre e (some (labelSpell l)) =
      (stationFamily.fibre e (some l)).image physicalSpell := by
  change (stationFamily.lift labelSpell).fibre e ((some l).map labelSpell) =
    (stationFamily.fibre e (some l)).image (GlueLift.liftTile labelSpell)
  exact Family.fibre_lift labelSpell
    P5TSpellReflect.labelSpell_injective stationFamily e (some l)

/-- A typed singleton receiver remains the exact String singleton. -/
theorem probe_string_singleton (e : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label)
    (h : stationFamily.fibre e (some l) = {v}) :
    stringFamily.fibre e (some (labelSpell l)) = {physicalSpell v} := by
  rw [probe_string_fibre e l, h, Finset.image_singleton]

/-- A typed empty receiver fibre stays empty after spelling. -/
theorem probe_string_empty (e : Direction 3) (l : Label)
    (h : stationFamily.fibre e (some l) = ∅) :
    stringFamily.fibre e (some (labelSpell l)) = ∅ := by
  rw [probe_string_fibre e l, h, Finset.image_empty]

end Tile.Section4.Round3.P5TFrameZeroProbe

#print axioms Tile.Section4.Round3.P5TFrameZeroProbe.probe_string_fibre
#print axioms Tile.Section4.Round3.P5TFrameZeroProbe.probe_string_singleton
#print axioms Tile.Section4.Round3.P5TFrameZeroProbe.probe_string_empty
