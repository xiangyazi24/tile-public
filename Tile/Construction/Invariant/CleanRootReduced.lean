/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Dispatch.Cube
import Tile.Construction.Take.Classification

/-!
# `finite_clean_and_root_ownership` from its remaining residuals

`docs/r5-m1m2-proof.md` §§4.3–4.4 and `docs/r5-m3-proof.md` §4.2.
`Tile.Construction.Dispatch.Cube.cleanRootObligations_of` reduces the field to four residuals: the
outgoing half of the registration envelope, canonical dispatch roots (`RootsCanonical`, added
2026-10-17 because the TRAVEL pass counts need the seed counters,
`docs/r5-outgoing-envelope-proof.md` §§4–5), no fresh seed centre, and the first-opening
sponsor.
No fresh seed centre is now proved from birth authentication
(`Tile.Construction.Take.Classification.noFreshSeedCentre_of`).

* `CleanRootTwoResiduals`: the outgoing half `OutgoingFromDispatch`, `RootsCanonical` and
  `FirstOpeningSponsor`, under exactly the field's premises (the name is kept; the outgoing
  half and `RootsCanonical` together replace the former outgoing residual);
* `finite_clean_and_root_ownership_of_two`: the exact type of the field from them.  This is a
  reduction, not a discharge.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.CleanRootReduced

open Tile.ATAM Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0

/-- **The two remaining residuals of `finite_clean_and_root_ownership`**, under exactly the
field's premises. -/
def CleanRootTwoResiduals : Prop :=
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
    BirthAuthentication code hcode hseed →
      Nonempty (Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed) ∧
        Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed ∧
        Tile.Construction.Invariant.RootOwnership.FirstOpeningSponsor code hcode hseed

/-- **The exact type of `I2Open.finite_clean_and_root_ownership`** from the two residuals. -/
theorem finite_clean_and_root_ownership_of_two (h : CleanRootTwoResiduals) :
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
  Tile.Construction.Invariant.RootOwnership.finite_clean_and_root_ownership_of
    (Tile.Construction.Dispatch.Cube.cleanRootObligations_of
      (fun certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth =>
        let hr := h certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
        ⟨hr.1, hr.2.1, Tile.Construction.Take.Classification.noFreshSeedCentre_of code hcode hseed
            hbirth,
          hr.2.2⟩))

#print axioms CleanRootTwoResiduals
#print axioms finite_clean_and_root_ownership_of_two

end Tile.Construction.Invariant.CleanRootReduced
