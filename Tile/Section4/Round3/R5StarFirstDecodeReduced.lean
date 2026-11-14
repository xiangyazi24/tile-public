/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTakeAuth
import Tile.Section4.Round3.R5StarAdm0
import Tile.Section4.Round3.R5StarTakeClassification
import Tile.Section4.Round3.R5StarRawCbp
import Tile.Section4.Round3.R5StarLftCodebook
import Tile.Section4.Round3.R5TravelRouteOK

/-!
# `first_decode_legality` from the single TRAVEL-source residual

`docs/r5-m1m2-proof.md` §§3.2–3.3.  `R5StarTakeAuth.first_decode_of_residuals` derives the
conclusion of `I2Open.first_decode_legality` for one event from the lane-C classification
statements and one lane-(A) residual.  The classification statements are now proved
(`R5StarTakeClassification.takeClassification`, `seedNoTakePrime`, `noSeedCentreBirth`).

* `TravelSourceEncoded`: the remaining residual, the `hTravel` hypothesis of
  `first_decode_of_residuals` quantified over the field's event, BEFORE producibility and
  authenticated AFTER history (with its materials): every receiver whose original input comes
  from an earlier TRAVEL route has an encoded source already represented before the event.
* `first_decode_legality_of`: the exact type of the field, from `TravelSourceEncoded` under the
  field's own static premises.  This is a reduction, not a discharge.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFirstDecodeReduced

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarReceiverInput R5StarTakeAuth R5StarAdm0

/-- **The single remaining residual of `first_decode_legality`** (lane A, TRAVEL source):
the `hTravel` premise of `R5StarTakeAuth.first_decode_of_residuals`, at every event, BEFORE
state and authenticated AFTER history of the field. -/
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
    (hTravel : ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      TravelSourceEncoded code hcode hseed) :
    ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {before after : (simulator code hcode hseed).State},
        (simulator code hcode hseed).OneStepEvent before after →
        (simulator code hcode hseed).Producible before →
        ∀ (history : SourceHistory code hcode hseed after)
          (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
          SourceMaterial.AuthenticatedMaterials ancestry →
          ∀ (x : Position 2) (tile : TileType 2 (GluePort code.Label)),
            (representation code hcode hseed).represented Paper.GridLayout.slice before.1 x = none →
            (representation code hcode hseed).represented Paper.GridLayout.slice after.1 x = some tile →
            ∀ alpha : (code.system hcode).State, (code.system hcode).Producible alpha →
              alpha.1 = (representation code hcode hseed).represented Paper.GridLayout.slice before.1 →
              (code.system hcode).CanAttach alpha x tile := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed before after event
    hbefore history raw ancestry materials x tile h0 hx alpha _ hα
  exact first_decode_of_residuals code hcode hseed h1 valid
    (R5StarTakeClassification.takeClassification code hcode hseed)
    (R5StarTakeClassification.seedNoTakePrime code hcode hseed)
    (R5StarTakeClassification.noSeedCentreBirth code hcode hseed) event hbefore ancestry
    (hTravel certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed event hbefore
      history raw ancestry materials)
    x tile h0 hx alpha hα

#print axioms TravelSourceEncoded
#print axioms first_decode_legality_of

end Tile.Section4.Round3.R5StarFirstDecodeReduced
