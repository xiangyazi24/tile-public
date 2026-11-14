/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Advance
import Tile.ATAM.AmbientReplay
import Tile.ATAM.DeclaredPass
import Tile.ATAM.EnvFromProvenance
import Tile.ATAM.FiniteBlockChain
import Tile.ATAM.FiniteRun
import Tile.ATAM.Frontier
import Tile.ATAM.GlueLift
import Tile.ATAM.InventoryExtension
import Tile.ATAM.InventoryReplayInert
import Tile.ATAM.Locality
import Tile.ATAM.OmegaDeletedFuture
import Tile.ATAM.OmegaKeptSupportProjection
import Tile.ATAM.PassProgram
import Tile.ATAM.PassService
import Tile.ATAM.PassServiceWriteCensus
import Tile.ATAM.PointwiseInvariant
import Tile.ATAM.PrivateBondTable
import Tile.ATAM.Replay
import Tile.ATAM.Sequence
import Tile.ATAM.SingletonRoot
import Tile.ATAM.SpatialBlock
import Tile.ATAM.Terminal
import Tile.ATAM.Transitivity
import Tile.ATAM.TranslateForcedPrefix
import Tile.ATAM.TranslateFrontier
import Tile.Blocks.Clean
import Tile.Blocks.StatewiseClean
import Tile.Checker.FiniteSingletonRouteEffect
import Tile.Checker.FiniteSingletonRouteHandoff
import Tile.Checker.FiniteSingletonRouteRegional
import Tile.Checker.FiniteSingletonRouteTranslation
import Tile.Checker.FiniteSingletonTraceCertificate
import Tile.Checker.PhysicalBonds
import Tile.Checker.ReceiverExtension
import Tile.Checker.RelabelInventoryExtension
import Tile.Checker.RouteTransport
import Tile.Checker.TreeStock
import Tile.Checker.TreeStockFast
import Tile.Gadgets.Competition.PinwheelQuadrant
import Tile.Gadgets.Competition.SerialUnionFrontier
import Tile.Section4.Round3.CarriedWordSelection
import Tile.Section4.Round3.CommitDecoder
import Tile.Section4.Round3.MacroSeedR5Decode
import Tile.Section4.Round3.MacroSeedR5Lane
import Tile.Section4.Round3.P5LawU
import Tile.Section4.Round3.P7RegionShallow
import Tile.Section4.Round3.PassDriver
import Tile.Section4.Round3.PassDriverBF0oSelect
import Tile.Section4.Round3.PassDriverBF1eSelect
import Tile.Section4.Round3.PassDriverBF1oSelect
import Tile.Section4.Round3.PassDriverBF2eSelect
import Tile.Section4.Round3.PassDriverBF2oSelect
import Tile.Section4.Round3.PassDriverBF3eSelect
import Tile.Section4.Round3.PassDriverBF3oSelect
import Tile.Section4.Round3.PassDriverBFOutTable
import Tile.Section4.Round3.PassDriverBFSelect
import Tile.Section4.Round3.PassDriverChainProbeCut
import Tile.Section4.Round3.PassDriverChoice
import Tile.Section4.Round3.PassDriverDeclared
import Tile.Section4.Round3.PassDriverFollow
import Tile.Section4.Round3.PassDriverFupFanTables
import Tile.Section4.Round3.PassDriverFupStage
import Tile.Section4.Round3.PassDriverProbe
import Tile.Section4.Round3.PassDriverProbeInstance
import Tile.Section4.Round3.PassDriverQ6ser
import Tile.Section4.Round3.PassDriverQ6serTableData
import Tile.Section4.Round3.PassDriverRaceChecks
import Tile.Section4.Round3.PassDriverRaceGenerated
import Tile.Section4.Round3.PassDriverRaceStock
import Tile.Section4.Round3.PassDriverReturn
import Tile.Section4.Round3.PassDriverReturnGenerated
import Tile.Section4.Round3.PassDriverReturnInstance
import Tile.Section4.Round3.PassDriverReturnStock
import Tile.Section4.Round3.PassDriverShift
import Tile.Section4.Round3.PassDriverTdnChain
import Tile.Section4.Round3.PassDriverTdnKPass
import Tile.Section4.Round3.PassDriverTdnTables
import Tile.Section4.Round3.ProbeGuideProducer
import Tile.Section4.Round3.ProbeRowLedger
import Tile.Section4.Round3.ProbeRowTransport
import Tile.Section4.Round3.ProbeRowsRegionalComplete
import Tile.Section4.Round3.ProbeSeamStartSafe
import Tile.Section4.Round3.Q6serChainMaterial
import Tile.Section4.Round3.Q6serGenEven.Templates
import Tile.Section4.Round3.Q6serOrder
import Tile.Section4.Round3.Q6serRetFrame
import Tile.Section4.Round3.Q6serStationSides
import Tile.Section4.Round3.R5AlignChain
import Tile.Section4.Round3.R5AttributionSlots2
import Tile.Section4.Round3.R5ChainCrossTdnPhysicalShape
import Tile.Section4.Round3.R5ChainLiftOutBox
import Tile.Section4.Round3.R5ChainTemplatesAll
import Tile.Section4.Round3.R5ChoiceTransport
import Tile.Section4.Round3.R5ClaimFactsS4
import Tile.Section4.Round3.R5CodeBuilderSeed
import Tile.Section4.Round3.R5CommitLegal
import Tile.Section4.Round3.R5DeliveryPayload
import Tile.Section4.Round3.R5DispatchPresenterChainA
import Tile.Section4.Round3.R5FamNativeCentre
import Tile.Section4.Round3.R5FamNativeIntake
import Tile.Section4.Round3.R5FanStructuralJ
import Tile.Section4.Round3.R5ForeignLabelCensusHard
import Tile.Section4.Round3.R5FupFanJForm
import Tile.Section4.Round3.R5HomeA4Native
import Tile.Section4.Round3.R5IntakeTailRuns
import Tile.Section4.Round3.R5LaneExtra
import Tile.Section4.Round3.R5Lift1J
import Tile.Section4.Round3.R5Lift1RouteJ
import Tile.Section4.Round3.R5NativeDecodeTables
import Tile.Section4.Round3.R5NativeKeyParams
import Tile.Section4.Round3.R5NativeKeysClaims
import Tile.Section4.Round3.R5NativeRetLaunch
import Tile.Section4.Round3.R5NativeSeedCerts
import Tile.Section4.Round3.R5NativeSelectClassifier
import Tile.Section4.Round3.R5NativeWriters
import Tile.Section4.Round3.R5NativeWritersFull
import Tile.Section4.Round3.R5NativeWritersSound
import Tile.Section4.Round3.R5OutBtermLiftJ
import Tile.Section4.Round3.R5RawOffered
import Tile.Section4.Round3.R5SeedInput
import Tile.Section4.Round3.R5SeedInputsNative
import Tile.Section4.Round3.R5SeedRootedNative
import Tile.Section4.Round3.R5SelectCertSel
import Tile.Section4.Round3.R5SelectOrigin
import Tile.Section4.Round3.R5SelectPayload
import Tile.Section4.Round3.R5SelectPubSound
import Tile.Section4.Round3.R5SelectSiteIndex
import Tile.Section4.Round3.R5SelectSites
import Tile.Section4.Round3.R5SelectTakeSites
import Tile.Section4.Round3.R5ServiceModel
import Tile.Section4.Round3.R5ServiceSeam
import Tile.Section4.Round3.R5TakeAuthNative
import Tile.Section4.Round3.R5TakeLastNative
import Tile.Section4.Round3.R5TdnRouteJ
import Tile.Section4.Round3.R5TdnStructJ
import Tile.Section4.Round3.R5TravelJ
import Tile.Section4.Round3.R5Witness
import Tile.Section4.Round3.R5WordCodec
import Tile.Section4.Round3.R5ZoneTable
import Tile.Section4.Round3.RetentionHome
import Tile.Section4.Round3.RotationEquivariance
import Tile.Section4.Round3.ScaleR5
import Tile.Section4.U4.DelayStructuralStageGeometry
import Tile.Section4.U4.FanStructuralDriver
import Tile.Section4.U4.FanStructuralHeadConsumer
import Tile.Section4.U4.FanStructuralHeadFibre
import Tile.Section4.U4.FanStructuralHeadForkSteps
import Tile.Section4.U4.FanStructuralHeadSegments
import Tile.Section4.U4.FanStructuralLowerWestRoute
import Tile.Section4.U4.FanStructuralMiddleForkLowerFibre
import Tile.Section4.U4.FanStructuralMiddleForkLowerStep
import Tile.Section4.U4.FanStructuralMiddleForkStep
import Tile.Section4.U4.FanStructuralMiddleSegmentFirst
import Tile.Section4.U4.FanStructuralMiddleSegmentIdentity
import Tile.Section4.U4.FanStructuralMiddleWestFullRoute
import Tile.Section4.U4.FanStructuralReleaseForkBranch
import Tile.Section4.U4.FanStructuralReleaseTailFork
import Tile.Section4.U4.FanStructuralSegmentSeparation
import Tile.Section4.U4.FanStructuralSegmentTranslation
import Tile.Section4.U4.P5SeamCatalogR5
import Tile.Section4.U4.P5StringPrefix
import Tile.Section4.U4.R5Platform
import Tile.Section4.U4.R5SeedInventory
import Tile.Section4.U4.StringReplaceCertificate
import Tile.Section4.U4.TravelTdnJ
import Tile.Simulation.AnchorMacrostep
import Tile.Simulation.CanonicalSimulation
import Tile.Simulation.ConstructiveImageSound
import Tile.Simulation.FreshBlockBond
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.Round3.R5RotatedRef
import Tile.Section4.Round3.R5NativeDispData

open Tile.Section4.Round3.R5NativeDispData (FTile ATile STile LocalPoint CodeData window Masks)
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

set_option linter.unusedSectionVars false

namespace Tile.Section4.Round3.R5NativeDispDataPB

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro)
open Tile.Section4.U4
open R5FupFanJForm (FupLaw refFup)
open R5SeedRootedNative (CBPCodebookNamespaced presenter seedClosure)
open R5RotatedRef
  (FaceRel SpellFaithful faceMap faceRel_faceMap spellFaithful_of_injective)
open FanStructuralCore (Parity Bay)
open FanStructuralDriver (fanDriver)
open FanStructuralStation (stationFamily mem_stationFamily_stock_iff)
open FanStructuralRoute (headPoints segmentPiece)
open FanStructuralRouteRoles (routeRoleFamily)
open FanStructuralRouteCoverage (role_mem tailPiece_mem segmentPiece_mem)
open FanStructuralHeadSegments (headPositionNat)
open FanStructuralHeadRanges (headMoveNat headAList headBList headCList)
open FanStructuralHeadConsumer (headSchedule)
open FanStructuralHeadForkSteps (gatePosition)
open FanStructuralReleaseCut (releasePrefix)
open FanStructuralLowerWestRoute (lowerWestRoute westMoveNat)
open FanStructuralLowerSteps (lowerMoveNat)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
variable {D : CodeData (code := code) (hcode := hcode)}

/-! Face rotation and the unchanged installed String alphabet. -/

def qSide (side : Fin 4) : QuarterTurn :=
  QT.rhoPow (FupString.outerFrame side).val

def sigmaSide (side : Fin 4) : Equiv.Perm (Direction 3) :=
  FrameAction.dirPerm (qSide side)

private theorem sigmaSide_opp (side : Fin 4) (e : Direction 3) :
    sigmaSide side e.opposite = (sigmaSide side e).opposite := by
  change (qSide side).rotateDirection e.opposite =
    ((qSide side).rotateDirection e).opposite
  exact QuarterTurn.rotateDirection_opposite (qSide side) e

def fupCode (side : Fin 4) (l : PassDriverFUPPieceGenerated.Label) : String :=
  FrozenFrames.label (FupString.outerFrame side) (FupString.labelName side l)

def fanCode (side : Fin 4) (l : FanStructuralCore.Label) : String :=
  FrozenFrames.label (FanString.outerFrame side) (FanString.labelName side l)

theorem fupCode_injective (side : Fin 4) : Function.Injective (fupCode side) :=
  (FrozenFrames.label_injective _).comp (FupString.labelName_injective side)

def unturnRender {L : Type} (q : QuarterTurn)
    (f : PhysicalTile 3 L → STile) (t : PhysicalTile 3 L) : STile :=
  rotateTile q.inverse (f t)

@[simp] theorem turn_unturn {L : Type} (q : QuarterTurn)
    (f : PhysicalTile 3 L → STile) (t : PhysicalTile 3 L) :
    rotateTile q (unturnRender q f t) = f t := by
  simpa only [unturnRender, QuarterTurn.inverse_inverse] using
    rotateTile_inverse q.inverse (f t)

theorem outer_sideIdx (d : Fin 4) :
    FupString.outerFrame (MacroSeedR5Lane.sideIdx d) = d := by
  fin_cases d <;> rfl

/-! The unconditional word-size and FAN source-generator facts. -/

theorem bits_render_ge_twelve (c : CarriedWord.Content) (mk : CarriedWord.Marks) :
    12 ≤ (R5SelectSiteIndex.bits (CarriedWord.render c mk)).length := by
  have hd : (R5SelectSiteIndex.bits
      [CarriedWord.Sym.D c.dig.1, CarriedWord.Sym.D c.dig.2]).length = 12 := rfl
  simp only [CarriedWord.render, CarriedWord.preSyms,
    R5SelectSiteIndex.bits_append, List.length_append, hd]
  omega

private theorem own_of_station {t : ATile}
    (h : t ∈ stationFamily.stock) : t ∈ FanString.ownFamily.stock := by
  change t ∈ (stationFamily.union routeRoleFamily).stock
  rw [Family.stock_union]
  exact Finset.mem_union_left _ h

private theorem own_of_route {t : ATile}
    (h : t ∈ routeRoleFamily.stock) : t ∈ FanString.ownFamily.stock := by
  change t ∈ (stationFamily.union routeRoleFamily).stock
  rw [Family.stock_union]
  exact Finset.mem_union_right _ h

private theorem headMoveNat_role (p : Parity) (k : Nat) :
    (headMoveNat p k).2 ∈ routeRoleFamily.stock := by
  unfold headMoveNat
  split_ifs <;> exact role_mem p (.head _)

private theorem westMoveNat_role (p : Parity) (k : Nat) :
    (westMoveNat p k).2 ∈ routeRoleFamily.stock := by
  unfold westMoveNat
  split_ifs <;> exact role_mem p (.west _)

/-- The FUP schedule still needs source membership and shared-tile exclusion. -/
theorem fup_owned_of_ref {t : FTile} (ht : t ∈ refFup.tileSet)
    (hn : t ∉ FupRestrict.excludedTiles) : t ∈ FupRestrict.fupFamily.stock := by
  rw [FupRestrict.fupFamily_eq, Family.stock_ofFinset]
  exact Finset.mem_sdiff.mpr ⟨ht, hn⟩

/-! Exact residual installation and whole-platform census premises. -/

/-! All offsets below are source offsets. No world-space FAN increment. -/

/-! NativePieces for a WORLD prefix and a PULLED-BACK dispatch tail. -/

/-- A CBP station-source or keyed-route-source generator **of the installed side `side`**,
rendered in its CBP frame (`CbpSourceTile` with the side fixed). -/
def CbpSourceTileS (side : Fin 4) (t : STile) : Prop :=
  (∃ i : (FamilySelect.stationStringFamily side).Index,
      t = R5DispatchPresenterChainA.cbpStationTile side i) ∨
    (∃ i : FamilySelectKeyedRouteStructural.Index,
      t = R5DispatchPresenterChainA.cbpKeyTile side i)

/-- A side-`side` CBP source tile is in the installed `.cbp side` stock. -/
theorem CbpSourceTileS.mem {side : Fin 4} {t : STile} (h : CbpSourceTileS side t) :
    t ∈ (R5Inventory.r5Inventory.family (.cbp side)).stock := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact R5DispatchPresenterChainA.cbpStationTile_mem side i
  · exact R5DispatchPresenterChainA.cbpKeyTile_mem side i

namespace NativePieces


end NativePieces

/-! A PB-aware ChainAInput with the same toChain/clean consumer interface. -/

/-! Concrete factory: native ALIGN/PACE prefix, corrected pushed tail. -/

end Tile.Section4.Round3.R5NativeDispDataPB
end
