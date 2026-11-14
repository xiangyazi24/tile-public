/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.I2HeadlineLedger
import Tile.Section4.Round3.R5StarOrientationFinal

/-! The I2 headline with no open field: the ledger's single remaining input,
the orientation certificate, is supplied by `R5StarOrientationFinal`. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.I2Unconditional
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
universe u

theorem i2 :
    PointwiseUniversalAt R5StarPlatform.platform 1 Paper.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  I2HeadlineLedger.i2_of_open ⟨R5StarOrientationFinal.orientation⟩

#check @i2
#print axioms i2

end Tile.Section4.Round3.I2Unconditional
