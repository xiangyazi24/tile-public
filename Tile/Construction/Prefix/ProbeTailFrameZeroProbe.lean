/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeTailSpellReflect
public import Tile.Construction.Prefix.ProbeFamily

@[expose] public section


/-!
# Frame-zero PROBE receiver fibres

The source station family is formed from typed structural station tiles and then spelled.
Injectivity of the complete PROBE label spelling reflects every queried String port to
its typed port, so the exact String receiver fibre is the image of the typed fibre.
This statement concerns the unrepaired `stringFamily` at frame zero.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailFrameZeroProbe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Prefix.ProbeFamily

/-- Every queried PROBE String port has exactly the spelled typed receiver fibre. -/
theorem probe_string_fibre (e : Direction 3) (l : Label) :
    stringFamily.fibre e (some (labelSpell l)) =
      (stationFamily.fibre e (some l)).image physicalSpell := by
  change (stationFamily.lift labelSpell).fibre e ((some l).map labelSpell) =
    (stationFamily.fibre e (some l)).image (GlueLift.liftTile labelSpell)
  exact Tile.Construction.Family.Family.fibre_lift labelSpell
    Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective stationFamily e (some l)

/-- A typed singleton receiver remains the exact String singleton. -/
theorem probe_string_singleton (e : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label)
    (h : stationFamily.fibre e (some l) = {v}) :
    stringFamily.fibre e (some (labelSpell l)) = {physicalSpell v} := by
  rw [probe_string_fibre e l, h, Finset.image_singleton]

end Tile.Construction.Prefix.ProbeTailFrameZeroProbe

#print axioms Tile.Construction.Prefix.ProbeTailFrameZeroProbe.probe_string_fibre
#print axioms Tile.Construction.Prefix.ProbeTailFrameZeroProbe.probe_string_singleton
