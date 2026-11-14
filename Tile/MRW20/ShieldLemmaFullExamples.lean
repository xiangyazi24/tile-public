/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ShieldLemmaFull
import Tile.MRW20.TwoWayExamples

/-!
# Non-vacuity for the repaired Lemma 3.1 pipeline

On `shieldF` (`TwoWayExamples`: one all-glue tile type `U`, seed `U@(−1,0)`,
`P = (0,0),(1,0),(2,0),(3,0)`, shield `(0,1,2)`, prefix normal form, `j < k`), row 33 holds
(`translatedRouteInD_F`), so the local repaired Lemma 3.1 applies with no remaining premise.
-/

namespace Tile
namespace MRW20
namespace RouteExampleF

open Geometry Geometry.Planar ATAM ATAM.Paths Route TwoWay Init ShieldExample

/-- The repaired Lemma 3.1 on `shieldF`, unconditional. -/
theorem repairedLemma31_F : PumpsWithVector sysE pathF 0 1 ∨ ShieldConflictWitness shieldF :=
  shieldF.pumps_or_conflict_of_route (show sysE.TemperatureOne from rfl) pathF_anchored rfl
    (by decide) translatedRouteInD_F

end RouteExampleF
end MRW20
end Tile
