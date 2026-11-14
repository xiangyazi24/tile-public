/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCleanRootReduced
import Tile.Section4.Round3.R5StarFirstOpening
import Tile.Section4.Round3.R5StarReceiverGeometry

/-!
# `finite_clean_and_root_ownership`

`docs/r5-m1m2-proof.md` §§4.3–4.4, `docs/r5-m3-proof.md` §4.2, review the source analysis §§4–6, §8.
The three residuals of `R5StarCleanRootReduced.CleanRootTwoResiduals` are discharged:

* the outgoing half: `R5StarOutgoingEnvelope.outgoingFromDispatch` (no premise);
* `RootsCanonical`: `R5StarSenderPrime.rootsCanonical` of the concrete chain facts
  `R5StarChainFactsOfEnvelope.chainFacts (receiverGeometry ..)`;
* `FirstOpeningSponsor`: `R5StarFirstOpening.firstOpeningSponsor` of the same chain facts and the
  field's premise `BirthAuthentication`.

`finite_clean_and_root_ownership` then has the exact type of the ledger field, through
`R5StarCleanRootReduced.finite_clean_and_root_ownership_of_two`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCleanRoot

open Tile.ATAM Tile.Simulation
open R5StarHistory R5StarAdm0

/-- The concrete chain facts of the outgoing envelope. -/
noncomputable def chainFacts (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : R5StarSenderPrime.ChainFacts code hcode hseed :=
  R5StarChainFactsOfEnvelope.chainFacts (R5StarReceiverGeometry.receiverGeometry code hcode hseed)

/-- **The residuals of the field, discharged.** -/
theorem cleanRootTwoResiduals : R5StarCleanRootReduced.CleanRootTwoResiduals :=
  fun _certificate _valid _ _ _ _ _ _ _ code hcode _h1 hseed hbirth =>
    ⟨⟨R5StarOutgoingEnvelope.outgoingFromDispatch⟩,
      R5StarSenderPrime.rootsCanonical (chainFacts code hcode hseed),
      R5StarFirstOpening.firstOpeningSponsor (chainFacts code hcode hseed) hbirth⟩

/-- **`I2Open.finite_clean_and_root_ownership`**, exact type, no premise. -/
theorem finite_clean_and_root_ownership :
    ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed :=
  R5StarCleanRootReduced.finite_clean_and_root_ownership_of_two cleanRootTwoResiduals

end Tile.Section4.Round3.R5StarCleanRoot

#print axioms Tile.Section4.Round3.R5StarCleanRoot.cleanRootTwoResiduals
#print axioms Tile.Section4.Round3.R5StarCleanRoot.finite_clean_and_root_ownership
