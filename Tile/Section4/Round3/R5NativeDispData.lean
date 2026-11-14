/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5DispatchPresenterChainA
public import Tile.ATAM.Advance
public import Tile.ATAM.AmbientReplay
public import Tile.ATAM.EnvFromProvenance
public import Tile.ATAM.FiniteBlockChain
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.Frontier
public import Tile.ATAM.GlueLift
public import Tile.ATAM.InventoryExtension
public import Tile.ATAM.InventoryReplayInert
public import Tile.ATAM.Locality
public import Tile.ATAM.OmegaDeletedFuture
public import Tile.ATAM.OmegaKeptSupportProjection
public import Tile.ATAM.PassProgram
public import Tile.ATAM.PassService
public import Tile.ATAM.PassServiceWriteCensus
public import Tile.ATAM.PointwiseInvariant
public import Tile.ATAM.PrivateBondTable
public import Tile.ATAM.Replay
public import Tile.ATAM.Sequence
public import Tile.ATAM.SingletonRoot
public import Tile.ATAM.SpatialBlock
public import Tile.ATAM.Terminal
public import Tile.ATAM.Transitivity
public import Tile.ATAM.TranslateForcedPrefix
public import Tile.ATAM.TranslateFrontier
public import Tile.Blocks.Clean
public import Tile.Blocks.StatewiseClean
public import Tile.Checker.FiniteSingletonRouteEffect
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Tile.Checker.FiniteSingletonTraceCertificate
public import Tile.Checker.PhysicalBonds
public import Tile.Checker.ReceiverExtension
public import Tile.Checker.RelabelInventoryExtension
public import Tile.Checker.RouteTransport
public import Tile.Checker.TreeStock
public import Tile.Checker.TreeStockFast
public import Tile.Gadgets.Competition.PinwheelQuadrant
public import Tile.Gadgets.Competition.SerialUnionFrontier
public import Tile.Section4.Round3.CarriedWordSelection
public import Tile.Section4.Round3.CommitDecoder
public import Tile.Section4.Round3.MacroSeedR5Decode
public import Tile.Section4.Round3.MacroSeedR5Lane
public import Tile.Section4.Round3.P5LawU
public import Tile.Section4.Round3.P7RegionShallow
public import Tile.Section4.Round3.PassDriver
public import Tile.Section4.Round3.PassDriverBF0oSelect
public import Tile.Section4.Round3.PassDriverBF1eSelect
public import Tile.Section4.Round3.PassDriverBF1oSelect
public import Tile.Section4.Round3.PassDriverBF2eSelect
public import Tile.Section4.Round3.PassDriverBF2oSelect
public import Tile.Section4.Round3.PassDriverBF3eSelect
public import Tile.Section4.Round3.PassDriverBF3oSelect
public import Tile.Section4.Round3.PassDriverBFOutTable
public import Tile.Section4.Round3.PassDriverBFSelect
public import Tile.Section4.Round3.PassDriverChainProbeCut
public import Tile.Section4.Round3.PassDriverChoice
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Section4.Round3.PassDriverFollow
public import Tile.Section4.Round3.PassDriverFupFanTables
public import Tile.Section4.Round3.PassDriverFupStage
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.PassDriverProbeInstance
public import Tile.Section4.Round3.PassDriverQ6ser
public import Tile.Section4.Round3.PassDriverQ6serTableData
public import Tile.Section4.Round3.PassDriverRaceChecks
public import Tile.Section4.Round3.PassDriverRaceGenerated
public import Tile.Section4.Round3.PassDriverRaceStock
public import Tile.Section4.Round3.PassDriverReturn
public import Tile.Section4.Round3.PassDriverReturnGenerated
public import Tile.Section4.Round3.PassDriverReturnInstance
public import Tile.Section4.Round3.PassDriverReturnStock
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Section4.Round3.PassDriverTdnChain
public import Tile.Section4.Round3.PassDriverTdnKPass
public import Tile.Section4.Round3.PassDriverTdnTables
public import Tile.Section4.Round3.ProbeGuideProducer
public import Tile.Section4.Round3.ProbeRowLedger
public import Tile.Section4.Round3.ProbeRowTransport
public import Tile.Section4.Round3.ProbeRowsRegionalComplete
public import Tile.Section4.Round3.ProbeSeamStartSafe
public import Tile.Section4.Round3.Q6serChainMaterial
public import Tile.Section4.Round3.Q6serGenEven.Templates
public import Tile.Section4.Round3.Q6serOrder
public import Tile.Section4.Round3.Q6serRetFrame
public import Tile.Section4.Round3.Q6serStationSides
public import Tile.Section4.Round3.R5AlignChain
public import Tile.Section4.Round3.R5AttributionSlots2
public import Tile.Section4.Round3.R5ChainCrossTdnPhysicalShape
public import Tile.Section4.Round3.R5ChainLiftOutBox
public import Tile.Section4.Round3.R5ChainTemplatesAll
public import Tile.Section4.Round3.R5ChoiceTransport
public import Tile.Section4.Round3.R5ClaimFactsS4
public import Tile.Section4.Round3.R5CodeBuilderSeed
public import Tile.Section4.Round3.R5CommitLegal
public import Tile.Section4.Round3.R5DeliveryPayload
public import Tile.Section4.Round3.R5FamNativeCentre
public import Tile.Section4.Round3.R5FamNativeIntake
public import Tile.Section4.Round3.R5FanStructuralJ
public import Tile.Section4.Round3.R5FupFanJForm
public import Tile.Section4.Round3.R5HomeA4Native
public import Tile.Section4.Round3.R5IntakeTailLaws
public import Tile.Section4.Round3.R5LaneExtra
public import Tile.Section4.Round3.R5Lift1J
public import Tile.Section4.Round3.R5Lift1RouteJ
public import Tile.Section4.Round3.R5NativeDecodeTables
public import Tile.Section4.Round3.R5NativeKeyParams
public import Tile.Section4.Round3.R5NativeKeysClaims
public import Tile.Section4.Round3.R5NativeRetLaunch
public import Tile.Section4.Round3.R5NativeSeedCerts
public import Tile.Section4.Round3.R5NativeWriters
public import Tile.Section4.Round3.R5NativeWritersFull
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5OutBtermLiftJ
public import Tile.Section4.Round3.R5RawOffered
public import Tile.Section4.Round3.R5SeedInput
public import Tile.Section4.Round3.R5SeedInputsNative
public import Tile.Section4.Round3.R5SeedRootedNative
public import Tile.Section4.Round3.R5SelectCertSel
public import Tile.Section4.Round3.R5SelectOrigin
public import Tile.Section4.Round3.R5SelectPayload
public import Tile.Section4.Round3.R5SelectPubSound
public import Tile.Section4.Round3.R5SelectSiteIndex
public import Tile.Section4.Round3.R5SelectSites
public import Tile.Section4.Round3.R5SelectTakeSites
public import Tile.Section4.Round3.R5ServiceModel
public import Tile.Section4.Round3.R5ServiceSeam
public import Tile.Section4.Round3.R5TakeAuthNative
public import Tile.Section4.Round3.R5TakeLastNative
public import Tile.Section4.Round3.R5TdnRouteJ
public import Tile.Section4.Round3.R5TdnStructJ
public import Tile.Section4.Round3.R5TravelJ
public import Tile.Section4.Round3.R5Witness
public import Tile.Section4.Round3.R5WordCodec
public import Tile.Section4.Round3.RetentionHome
public import Tile.Section4.Round3.RotationEquivariance
public import Tile.Section4.Round3.ScaleR5
public import Tile.Section4.U4.DelayStructuralStageGeometry
public import Tile.Section4.U4.FanStructuralHeadConsumer
public import Tile.Section4.U4.FanStructuralHeadForkSteps
public import Tile.Section4.U4.FanStructuralHeadSegments
public import Tile.Section4.U4.FanStructuralLowerWestConsumer
public import Tile.Section4.U4.FanStructuralLowerWestRoute
public import Tile.Section4.U4.FanStructuralMiddleForkLowerFibre
public import Tile.Section4.U4.FanStructuralMiddleForkLowerStep
public import Tile.Section4.U4.FanStructuralMiddleForkStep
public import Tile.Section4.U4.FanStructuralMiddleSegmentFirst
public import Tile.Section4.U4.FanStructuralMiddleSegmentIdentity
public import Tile.Section4.U4.FanStructuralMiddleWestFullRoute
public import Tile.Section4.U4.FanStructuralPositions
public import Tile.Section4.U4.FanStructuralReleaseGuideBlocker
public import Tile.Section4.U4.FanStructuralReleaseTailFork
public import Tile.Section4.U4.FanStructuralSegmentSeparation
public import Tile.Section4.U4.FanStructuralSegmentTranslation
public import Tile.Section4.U4.R5Platform
public import Tile.Section4.U4.R5SeedInventory
public import Tile.Section4.U4.StringReplaceCertificate
public import Tile.Section4.U4.TravelTdnJ
public import Tile.Simulation.AnchorMacrostep
public import Tile.Simulation.CanonicalSimulation
public import Tile.Simulation.ConstructiveImageSound
public import Tile.Simulation.FreshBlockBond
public import Tile.Section4.Round3.R5ZoneTable
public import Tile.Section4.Round3.R5NativeSelectClassifier

@[expose] public section



set_option autoImplicit false
set_option quotPrecheck false


namespace Tile.Section4.Round3.R5NativeDispData


open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro)
open Tile.Section4.U4
open R5Witness (R5CodeData)
open R5AlignChain (phaseT)
open R5AlignPaceJ (passParity)
open R5FanStructuralJ (FanLawS refFanS fanRenderS)
open R5FupFanJForm (FupLaw refFup)
open R5DispatchPresenterChainA (fupRender cbpStationTile cbpKeyTile CbpSourceTile ScheduleIn)
open R5SeedRootedNative (CBPCodebookNamespaced presenter seedClosure)
open FanStructuralCore (Bay)
open FanStructuralDriver (fanDriver)
open FanStructuralRoute (headPoints segmentPiece)
open FanStructuralHeadSegments (headPositionNat)
open FanStructuralHeadForkSteps (gatePosition)
open FanStructuralReleaseCut (releasePrefix)
open FanStructuralLowerWestRoute (lowerWestRoute)


noncomputable section


abbrev FTile := PhysicalTile 3 PassDriverFUPPieceGenerated.Label
abbrev ATile := PhysicalTile 3 FanStructuralCore.Label
abbrev STile := PhysicalTile 3 String
abbrev LocalPoint := ℤ × ℤ × ℤ


variable {code : CanonicalTargetCode 2} {hcode : code.Valid}


abbrev CodeData :=
  R5CodeData R5Platform.platform R5Platform.tileIndex code hcode


variable {D : CodeData (code := code) (hcode := hcode)}


def window (D : CodeData (code := code) (hcode := hcode))
    (b : Macro) (Z : LocalPoint → Prop) : Set (Position 3) :=
  R5ZoneTable.dispZone D.n b Z


/-- Exception predicates are data; their safety and receiver laws are proofs. -/
structure Masks where
  XF : FTile → Direction 3 → Prop
  XA : ATile → Direction 3 → Prop

