/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenCodebookDescriptorFacts
import Tile.Construction.Passes.Cbp.DescriptorFacts
import Tile.Construction.Return.DescriptorFacts
import Tile.Construction.Seed.ForeignLabelCensusHard
import Tile.Construction.Labels.SelExhaustion
import Tile.Construction.Family.GateFibre2
import Tile.Construction.Family.GateFibre3
import Tile.Construction.Family.AlphabetPresenter
import Tile.Construction.Passes.Delay.StageJ
import Tile.Construction.Family.ExemptWorld
import Tile.Construction.Passes.Delay.TrvRouteExclusion
import Tile.Construction.Family.TipFibreCensus
import Tile.Construction.Race.ApexEdgeFibre
import Tile.Construction.Passes.Delay.Census0

/-!
# Ten carried codebook premises, proved

The three dictionary providers derive their original predicates from descriptor
constructors and actual generated lookup definitions. No historical codebook
certificate module is imported. Kernel acceptance is recorded separately.

Each premise below is stated in its census module as a property of
`Tile.Construction.Prefix.EvenLabelData.labelAt`. `Tile.Construction.Prefix.EvenCodebookPremises`
restates it with the same body (predicates and literal heads copied, with the defining module
named), so every proof here is the U4 theorem, accepted up to unfolding of definitions.

Consumers:
* field 7 (`seed_rooted`): `Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced` and
  `Tile.Construction.Seed.RootedNative.Q6ECodebookStem`, the `hcbp`/`hq6e` inputs of
  `Tile.Construction.Seed.RootedNative.foreignLabelCensus_native` and
  `R5ResidualsAssembly5.t1u1_of_asm5Inputs`;
* field 8 (`take_last`, `StaticFacts`): `Tile.Construction.Labels.BFNamespaceCensus.Q6ECodebookBF`,
  `Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF` and
  `Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved


theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

theorem retCodebookBF : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF :=
  Tile.Construction.Return.DescriptorFacts.retCodebookBF

theorem q6eCodebookBF : Tile.Construction.Labels.BFNamespaceCensus.Q6ECodebookBF :=
  Tile.Construction.Prefix.Q6ECodebook.q6eCodebookBF

theorem q6eCodebookGate3 : Tile.Construction.Family.GateFibre3.Q6ECodebookGate :=
  Tile.Construction.Prefix.Q6ECodebook.q6eCodebookGate3

theorem q6eCodebookZStem : Tile.Construction.Family.AlphabetPresenter.Q6ECodebookZStem :=
  Tile.Construction.Prefix.Q6ECodebook.q6eCodebookZStem

theorem q6eCodebookCentreFree : Tile.Construction.Family.FamNativeCentre.Q6ECodebookCentreFree :=
  Tile.Construction.Prefix.Q6ECodebook.q6eCodebookCentreFree

theorem q6eCodebookEdgeFree : Tile.Construction.Family.FamNativeCentre.Q6ECodebookEdgeFree :=
  Tile.Construction.Prefix.Q6ECodebook.q6eCodebookEdgeFree

end Tile.Construction.Family.CodebookPremisesProved

#print axioms Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
#print axioms Tile.Construction.Family.CodebookPremisesProved.retCodebookBF
#print axioms Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
#print axioms Tile.Construction.Family.CodebookPremisesProved.q6eCodebookGate3
#print axioms Tile.Construction.Family.CodebookPremisesProved.q6eCodebookZStem
#print axioms Tile.Construction.Family.CodebookPremisesProved.q6eCodebookCentreFree
#print axioms Tile.Construction.Family.CodebookPremisesProved.q6eCodebookEdgeFree
