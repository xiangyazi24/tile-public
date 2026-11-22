/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Platform.PointwiseUniversalReduction
import Tile.Construction.Orientation.Certificate

/-! The I2 headline with no open field: the ledger's single remaining input,
the orientation certificate, is supplied by `Tile.Construction.Orientation.Certificate`. -/
set_option autoImplicit false

namespace Tile.Construction.Platform.PointwiseUniversal
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
universe u

theorem i2 :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  Tile.Construction.Platform.PointwiseUniversalReduction.i2_of_open
      ⟨Tile.Construction.Orientation.Certificate.orientation⟩

#check @i2
#print axioms i2

end Tile.Construction.Platform.PointwiseUniversal
