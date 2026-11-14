/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.U4.Q6ECodebook.DescriptorFacts
import Tile.Section4.U4.CBPDescriptorFacts
import Tile.Section4.U4.ReturnDescriptorFacts
import Tile.Section4.Round3.R5ForeignLabelCensusHard
import Tile.Section4.Round3.R5SelExhaustion
import Tile.Section4.Round3.R5GateFibre2
import Tile.Section4.Round3.R5GateFibre3
import Tile.Section4.Round3.R5FamilyAlphabetPresenter
import Tile.Section4.Round3.R5DelayStageJ
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.U4.DelayStructuralTrvRouteExclusion
import Tile.Section4.Round3.R5TipFibreCensus
import Tile.Section4.Round3.R5ApexEdgeFibre
import Tile.Section4.Round3.R5DelayCensus0

/-!
# Ten carried codebook premises, proved

The three dictionary providers derive their original predicates from descriptor
constructors and actual generated lookup definitions. No historical codebook
certificate module is imported. Kernel acceptance is recorded separately.

Each premise below is stated in its census module as a property of `Q6EvenLabelData.labelAt`.
`Q6ECodebook.Premises` restates it with the same body (predicates and literal heads copied, with
the defining module named), so every proof here is the U4 theorem, accepted up to unfolding of
definitions.

Consumers:
* field 7 (`seed_rooted`): `R5SeedRootedNative.CBPCodebookNamespaced` and
  `R5SeedRootedNative.Q6ECodebookStem`, the `hcbp`/`hq6e` inputs of
  `R5SeedRootedNative.foreignLabelCensus_native` and `R5ResidualsAssembly5.t1u1_of_asm5Inputs`;
* field 8 (`take_last`, `StaticFacts`): `R5BFNamespaceCensus.Q6ECodebookBF`,
  `R5BFNamespaceCensus.RetCodebookBF` and `R5SeedRootedNative.CBPCodebookNamespaced`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CodebookPremisesProved

open Tile.Section4.U4

theorem cbpCodebookNamespaced : R5SeedRootedNative.CBPCodebookNamespaced :=
  CBPDescriptorFacts.cbpCodebookNamespaced

theorem retCodebookBF : R5BFNamespaceCensus.RetCodebookBF :=
  ReturnDescriptorFacts.retCodebookBF

theorem q6eCodebookStem : R5SeedRootedNative.Q6ECodebookStem :=
  Q6ECodebook.q6eCodebookStem

theorem q6eCodebookBF : R5BFNamespaceCensus.Q6ECodebookBF :=
  Q6ECodebook.q6eCodebookBF

theorem q6eCodebookGate2 : R5GateFibre2.Q6ECodebookGate :=
  Q6ECodebook.q6eCodebookGate2

theorem q6eCodebookGate3 : R5GateFibre3.Q6ECodebookGate :=
  Q6ECodebook.q6eCodebookGate3

theorem q6eCodebookZStem : R5FamilyAlphabetPresenter.Q6ECodebookZStem :=
  Q6ECodebook.q6eCodebookZStem

theorem q6eCodebookCentreFree : R5FamNativeCentre.Q6ECodebookCentreFree :=
  Q6ECodebook.q6eCodebookCentreFree

theorem q6eCodebookEdgeFree : R5FamNativeCentre.Q6ECodebookEdgeFree :=
  Q6ECodebook.q6eCodebookEdgeFree

end Tile.Section4.Round3.R5CodebookPremisesProved

#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.cbpCodebookNamespaced
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.retCodebookBF
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.q6eCodebookStem
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.q6eCodebookBF
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.q6eCodebookGate2
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.q6eCodebookGate3
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.q6eCodebookZStem
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.q6eCodebookCentreFree
#print axioms Tile.Section4.Round3.R5CodebookPremisesProved.q6eCodebookEdgeFree
