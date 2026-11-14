/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Corollary12
import Tile.MRW20.Corollary12Omega
import Tile.MRW20.Headline

/-!
# MRW20 Corollary 1.2 (2HAM), unconditional

The signed statement list of 2026-11-10 (the source analysis, an earlier draft COR12, cold the source analysis, adjudication the source analysis) reserved the names
`corollary_1_2` and `corollary_1_2_ray` for the forms without the Lemma 3.1 premise. Lemma 3.1 is now proved
(`lemma_3_1`, `Tile/MRW20/Headline.lean`), so they are the conditional forms applied to it.
-/

namespace Tile
namespace MRW20

open Geometry ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- **MRW20 Corollary 1.2** (standard finite 2HAM semantics): a path producible in a temperature-one
2HAM system whose horizontal or vertical extent is at least `(88|T|)^(4|T|+1) - 1` is pumpable (every
finite prefix of the pumped ray is producible) or fragile (a produced supertile agrees with the path
at its first tile and conflicts with it in the same frame). -/
theorem corollary_1_2 (H : TwoHAM.System 2 Label)
    (P : TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      ExtentAtLeast P.nodes 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      ExtentAtLeast P.nodes 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.PrefixPumpable P ∨ H.Fragile2HAM P :=
  corollary_1_2_of_shieldLemma lemma_3_1 H P hP hlarge

/-- **MRW20 Corollary 1.2, one-way-infinite source.** -/
theorem corollary_1_2_ray (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      RayExtentAtLeast R 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayPrefixPumpable R ∨ H.RayFragile2HAM R :=
  corollary_1_2_ray_of_shieldLemma lemma_3_1 H R hR hlarge

/-- **MRW20 Corollary 1.2, omega-limit reading** (signed optional form): the pumped ray is the exact union of a
nested sequence of finitely produced assemblies (`OmegaPumpable`), or the path is fragile. -/
theorem corollary_1_2_omega (H : TwoHAM.System 2 Label)
    (P : TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      ExtentAtLeast P.nodes 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      ExtentAtLeast P.nodes 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.OmegaPumpable P ∨ H.Fragile2HAM P :=
  corollary_1_2_omega_of_shieldLemma lemma_3_1 H P hP hlarge

/-- **MRW20 Corollary 1.2, omega-limit reading, one-way-infinite source.** -/
theorem corollary_1_2_ray_omega (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      RayExtentAtLeast R 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayOmegaPumpable R ∨ H.RayFragile2HAM R :=
  corollary_1_2_ray_omega_of_shieldLemma lemma_3_1 H R hR hlarge

end MRW20
end Tile
