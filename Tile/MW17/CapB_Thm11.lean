/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.MW17.Thm_MW17_ten
import Tile.MW17.Lemmas.CapB
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

/-- **Goal** (plan node CAP-B, PLAN §1.1 lines 431-454; MW17 Theorem 1.1, T1IU Conjecture 1.4).
No planar tile platform is pointwise intrinsically universal at temperature 1 for the class of
all planar temperature-1 aTAM systems with finite seed (identity slice, scale free). -/
theorem thm_1_1.{u, v} {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
    (platform : Tile.Simulation.TilePlatform 2 SimulatorLabel) :
    ¬ Tile.Simulation.PointwiseUniversalAt platform 1
        (Tile.Blocks.SliceEmbedding.sameDimension 2)
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by
  exact MW17.Proofs.thm_1_1_of_wide_production_negation
    (fun S htemp N hN m R => MW17.not_equivalentProductions_flippedL S htemp N (by omega) m R)
        platform

end MW17
