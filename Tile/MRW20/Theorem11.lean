/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Main
import Tile.MRW20.Theorem46

/-!
# MRW20 Theorem 1.1 from Lemma 3.1 (integration of nodes 37 and 45)

Node 37 (`Tile/MRW20/Main.lean`) proves Theorem 1.1, finite and one-way-infinite forms, from
`Theorem46 Label`; node 45 (`Tile/MRW20/Theorem46.lean`) proves `Theorem46 Label` verbatim
(`theorem_4_6_forall_of_shieldLemma`) from the Lemma 3.1 interface `ShieldLemmaStatement Label`
(vector form, mrw. 712-717 with Definition 6). Composing them, MRW20 Theorem 1.1 (mrw. 115-117)
holds for every temperature-one system once Lemma 3.1 is proved: the Shield lemma is the only
remaining premise.
-/

namespace Tile
namespace MRW20

open Geometry ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- **MRW20 Theorem 1.1, finite form, conditional on Lemma 3.1 only** (mrw. 115-117). A
producible path of a temperature-one system whose horizontal or vertical extent is at least
`(8|T|)^(4|T|+1)(5|σ|+6) - 1` is pumpable or fragile. -/
theorem theorem_1_1_finite_of_shieldLemma (shieldLemma : ShieldLemmaStatement Label)
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    (P : TypedPath 2 S.glue.interactionLaw) (hP : ProduciblePath S P)
    (hlarge : ExtentAtLeast P.nodes 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) -
        1) ∨
      ExtentAtLeast P.nodes 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Pumpable S P ∨ FragilePath S P :=
  theorem_1_1_finite_of_theorem46 (theorem_4_6_forall_of_shieldLemma shieldLemma) S htemperature P
      hP hlarge

/-- **MRW20 Theorem 1.1, one-way-infinite form, conditional on Lemma 3.1 only.** -/
theorem theorem_1_1_omega_of_shieldLemma (shieldLemma : ShieldLemmaStatement Label)
    (S : System 2 Label) (htemperature : S.TemperatureOne) (R : TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, RayAnchored S S.seedState parent R)
    (hlarge : RayExtentAtLeast R 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    RayPumpable S R ∨ FragileRay S R :=
  theorem_1_1_omega_of_theorem46 (theorem_4_6_forall_of_shieldLemma shieldLemma) S htemperature R hR
      hlarge

end MRW20
end Tile
