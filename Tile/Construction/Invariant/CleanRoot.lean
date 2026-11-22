/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.CleanRootReduced
import Tile.Construction.Transport.FirstOpening
import Tile.Construction.Transport.ReceiverGeometry

/-!
# `finite_clean_and_root_ownership`

`docs/r5-m1m2-proof.md` §§4.3–4.4, `docs/r5-m3-proof.md` §4.2, review the source analysis §§4–6, §8.
The three residuals of `Tile.Construction.Invariant.CleanRootReduced.CleanRootTwoResiduals` are
discharged:

* the outgoing half: `Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch` (no
  premise);
* `RootsCanonical`: `Tile.Construction.Transport.SenderPrime.rootsCanonical` of the concrete chain
  facts `Tile.Construction.Chain.FactsOfEnvelope.chainFacts (receiverGeometry ..)`;
* `FirstOpeningSponsor`: `Tile.Construction.Transport.FirstOpening.firstOpeningSponsor` of the same
  chain facts and the field's premise `BirthAuthentication`.

`finite_clean_and_root_ownership` then has the exact type of the ledger field, through
`Tile.Construction.Invariant.CleanRootReduced.finite_clean_and_root_ownership_of_two`.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.CleanRoot

open Tile.ATAM Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

/-- The concrete chain facts of the outgoing envelope. -/
noncomputable def chainFacts (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Transport.SenderPrime.ChainFacts code hcode
        hseed :=
  Tile.Construction.Chain.FactsOfEnvelope.chainFacts
      (Tile.Construction.Transport.ReceiverGeometry.receiverGeometry code hcode hseed)

/-- **The residuals of the field, discharged.** -/
theorem cleanRootTwoResiduals :
    Tile.Construction.Invariant.CleanRootReduced.CleanRootTwoResiduals :=
  fun _certificate _valid _ _ _ _ _ _ _ code hcode _h1 hseed hbirth =>
    ⟨⟨Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch⟩,
      Tile.Construction.Transport.SenderPrime.rootsCanonical (chainFacts code hcode hseed),
      Tile.Construction.Transport.FirstOpening.firstOpeningSponsor (chainFacts code hcode hseed)
          hbirth⟩

/-- **`I2Open.finite_clean_and_root_ownership`**, exact type, no premise. -/
theorem finite_clean_and_root_ownership :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed :=
  Tile.Construction.Invariant.CleanRootReduced.finite_clean_and_root_ownership_of_two
      cleanRootTwoResiduals

end Tile.Construction.Invariant.CleanRoot

#print axioms Tile.Construction.Invariant.CleanRoot.cleanRootTwoResiduals
#print axioms Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership
