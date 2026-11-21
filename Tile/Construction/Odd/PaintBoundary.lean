/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Native.OutGenerators
import Tile.Construction.Intake.DispEnvTail
import Tile.Construction.Passes.Out.HaltCensus
import Tile.Construction.Native.DispData
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.TraceProved

set_option autoImplicit false

namespace Tile.Construction.Odd.PaintBoundary

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro)
open Tile.Construction.Select.Select
open Tile.Construction.Chain.LiftOutBox
  (bfData outTables outTables_data)

noncomputable section

/-- The the source analysis choice-metadata repair of the elbowed source data. -/
def repairChoice (D : Data) : Data :=
  { D.elbow with
    choiceKind := fun b bp =>
      if b then D.choiceKind b bp
      else Tile.Construction.Passes.Cbp.Elbow.saKind (D.choiceKind b bp) }

def correctedOddData (side : Fin 4) : Data :=
  repairChoice (Tile.Construction.Family.Select.oddData side)

/-- The repair changes no tile of the elbowed stock. -/
theorem corrected_stock (side : Fin 4) :
    (correctedOddData side).stock =
      (Tile.Construction.Family.Select.oddData side).elbow.stock := rfl

end
end Tile.Construction.Odd.PaintBoundary

#print axioms Tile.Construction.Odd.PaintBoundary.corrected_stock