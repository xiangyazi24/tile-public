/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ShieldLemmaFull
import Tile.MRW20.RouteRegionDeparture
import Tile.MRW20.Theorem11

/-!
# MRW20 headline theorems, unconditional

Meunier, Regnault, Woods, "The program-size complexity of self-assembled paths" (STOC 2020,
arXiv:2002.04012). This module discharges the last premise of the Lemma 3.1 assembly:

* Claim 3.13 (row 33) is `Route.translatedRouteInD_rows` (`RouteRegionDeparture.lean`);
* the full repaired Lemma 3.1 (`ShieldLemmaFullStatement`: pumpable with the shield vector, or a
  conflict witness in the shield workspace; errata MRW20-S43) is `shieldLemmaFull_of_rows` applied
  to it, and the printed form (pumpable with the vector, or fragile) follows;
* Theorem 4.6 and Theorem 1.1 (finite and one-way-infinite paths) then hold with exactly the
  paper's hypotheses. The conditional forms keep their `_of_shieldLemma` / `_of_theorem46` names.
-/

namespace Tile
namespace MRW20

open Geometry ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- **MRW20 Lemma 3.1, repaired full form** (mrw. 712-717 with errata MRW20-S43): for a producible
path at temperature one and any shield `(i, j, k)`, the path pumps with the shield vector `P_iP_j`,
or some producible path conflicts with it inside the shield workspace. -/
theorem lemma_3_1_full : ShieldLemmaFullStatement Label :=
  shieldLemmaFull_of_rows Route.translatedRouteInD_rows

/-- **MRW20 Lemma 3.1** in the interface used by Section 4: pumpable with the shield vector, or
fragile. -/
theorem lemma_3_1 : ShieldLemmaStatement Label :=
  shieldLemma_of_rows_full Route.translatedRouteInD_rows

/-- **MRW20 Theorem 4.6**, unconditional. -/
theorem theorem_4_6 : Theorem46 Label :=
  theorem_4_6_forall_of_shieldLemma lemma_3_1

/-- **MRW20 Theorem 1.1, finite form** (mrw. 115-117): a producible path of a temperature-one
system whose horizontal or vertical extent is at least `(8|T|)^(4|T|+1)(5|σ|+6) - 1` is pumpable or
fragile. -/
theorem theorem_1_1_finite (S : System 2 Label) (htemperature : S.TemperatureOne)
    (P : TypedPath 2 S.glue.interactionLaw) (hP : ProduciblePath S P)
    (hlarge : ExtentAtLeast P.nodes 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) -
        1) ∨
      ExtentAtLeast P.nodes 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Pumpable S P ∨ FragilePath S P :=
  theorem_1_1_finite_of_shieldLemma lemma_3_1 S htemperature P hP hlarge

/-- **MRW20 Theorem 1.1, one-way-infinite form** (Definition 1 allows one-way-infinite paths). -/
theorem theorem_1_1_omega (S : System 2 Label) (htemperature : S.TemperatureOne)
    (R : TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, RayAnchored S S.seedState parent R)
    (hlarge : RayExtentAtLeast R 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    RayPumpable S R ∨ FragileRay S R :=
  theorem_1_1_omega_of_shieldLemma lemma_3_1 S htemperature R hR hlarge

end MRW20
end Tile
