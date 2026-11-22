/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.Auth
import Tile.Construction.Passes.Cbp.Adm0
import Tile.Construction.Take.Classification
import Tile.Construction.Passes.Cbp.RawCbp
import Tile.Construction.Platform.StaticContracts
import Tile.Construction.Passes.Lift.LftCodebook
import Tile.Construction.Travel.RouteOK

/-!
# `first_decode_legality` from the single TRAVEL-source residual

`docs/r5-m1m2-proof.md` §§3.2–3.3.  `Tile.Construction.Take.Auth.first_decode_of_residuals` derives
the conclusion of `I2Open.first_decode_legality` for one event from the lane-C classification
statements and one lane-(A) residual.  The classification statements are now proved
(`Tile.Construction.Take.Classification.takeClassification`, `seedNoTakePrime`,
`noSeedCentreBirth`).

* `TravelSourceEncoded`: the remaining residual, the `hTravel` hypothesis of
  `first_decode_of_residuals` quantified over the field's event, BEFORE producibility and
  authenticated AFTER history (with its materials): every receiver whose original input comes
  from an earlier TRAVEL route has an encoded source already represented before the event.
* `first_decode_legality_of`: the exact type of the field, from `TravelSourceEncoded` under the
  field's own static premises.  This is a reduction, not a discharge.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeReduced

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ReceiverInput Tile.Construction.Take.Auth
open Tile.Construction.Passes.Cbp.Adm0

/-- **The single remaining residual of `first_decode_legality`** (lane A, TRAVEL source):
the `hTravel` premise of `Tile.Construction.Take.Auth.first_decode_of_residuals`, at every event,
BEFORE state and authenticated AFTER history of the field. -/
def TravelSourceEncoded (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {before after : (simulator code hcode hseed).State},
    (simulator code hcode hseed).OneStepEvent before after →
    (simulator code hcode hseed).Producible before →
    ∀ (history : SourceHistory code hcode hseed after)
      (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
      SourceMaterial.AuthenticatedMaterials ancestry →
      ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        (ancestry.registration src).source = .receiver context (.cd index) →
        TravelOrigin ancestry src context.original.bits →
        SourceEncoded code hcode hseed before context

/-- **The exact type of `I2Open.first_decode_legality`** from `TravelSourceEncoded` alone,
under the field's own static premises. -/
theorem first_decode_legality_of
    (hTravel : ∀ (certificate :
        Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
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
      TravelSourceEncoded code hcode hseed) :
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
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented
                Tile.Construction.Encoding.GridLayout.slice after.1 x = some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented
                  Tile.Construction.Encoding.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed before after event
    hbefore history raw ancestry materials x tile h0 hx alpha _ hα
  exact first_decode_of_residuals code hcode hseed h1 valid
    (Tile.Construction.Take.Classification.takeClassification code hcode hseed)
    (Tile.Construction.Take.Classification.seedNoTakePrime code hcode hseed)
    (Tile.Construction.Take.Classification.noSeedCentreBirth code hcode hseed) event hbefore
        ancestry
    (hTravel certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed event hbefore
      history raw ancestry materials)
    x tile h0 hx alpha hα

#print axioms TravelSourceEncoded
#print axioms first_decode_legality_of

end Tile.Construction.Invariant.FirstDecodeReduced
