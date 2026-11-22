/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Dispatch.PresenterChainA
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
public import Tile.Construction.Select.CarriedWordSelection
public import Tile.Construction.Native.CommitDecoder
public import Tile.Construction.Seed.MacroSeedDecode
public import Tile.Construction.Seed.MacroSeedLane
public import Tile.Construction.Native.ProbeTailLawU
public import Tile.Construction.Native.RegionShallow
public import Tile.Construction.Passes.Driver
public import Tile.Construction.Select.BF0oSelect
public import Tile.Construction.Select.BF1eSelect
public import Tile.Construction.Select.BF1oSelect
public import Tile.Construction.Select.BF2eSelect
public import Tile.Construction.Select.BF2oSelect
public import Tile.Construction.Select.BF3eSelect
public import Tile.Construction.Select.BF3oSelect
public import Tile.Construction.Select.OutTable
public import Tile.Construction.Select.PhysicalCarriedWord
public import Tile.Construction.Chain.ProbeCut
public import Tile.Construction.Passes.Choice
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Passes.Follow
public import Tile.Construction.Passes.Fup.FanTables
public import Tile.Construction.Passes.Fup.Stage
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Probe.Instance
public import Tile.Construction.Prefix.PrefixReader
public import Tile.Construction.Prefix.ReaderTableData
public import Tile.Construction.Race.Checks
public import Tile.Construction.Race.Generated
public import Tile.Construction.Race.Stock
public import Tile.Construction.Return.WinnerReturnForced
public import Tile.Construction.Return.Generated
public import Tile.Construction.Return.Stock
public import Tile.Construction.Passes.Shift
public import Tile.Construction.Passes.Tdn.KSep
public import Tile.Construction.Passes.RegionalCrossBlock
public import Tile.Construction.Probe.WindowRunAppend
public import Tile.Construction.Probe.WindowRunEffect
public import Tile.Construction.Passes.Tdn.KCells
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Tile.Checker.FiniteSeedCertificate
public import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
public import Tile.Construction.Probe.GuideProducer
public import Tile.Construction.Probe.RowLedger
public import Tile.Construction.Probe.RowTransport
public import Tile.Construction.Probe.RowsRegionalComplete
public import Tile.Construction.Probe.SeamStartSafe
public import Tile.Construction.Prefix.ReaderChainMaterial
public import Tile.Construction.Prefix.ReaderEvenTemplates
public import Tile.Construction.Prefix.ReaderOrder
public import Tile.Construction.Prefix.ReaderRetFrame
public import Tile.Construction.Prefix.ReaderStationSides
public import Tile.Construction.Align.Chain
public import Tile.Construction.Chain.CrossTdnPhysicalShape
public import Tile.Construction.Chain.LiftOutBox
public import Tile.Construction.Chain.TemplatesAll
public import Tile.Construction.Passes.ChoiceTransport
public import Tile.Construction.Native.ClaimFactsS4
public import Tile.Construction.Seed.CodeBuilderSeed
public import Tile.Construction.Native.CommitLegal
public import Tile.Construction.Intake.DeliveryPayload
public import Tile.Construction.Family.FamNativeCentre
public import Tile.Construction.Family.FamNativeIntake
public import Tile.Construction.Passes.Fan.J
public import Tile.Construction.Passes.Fup.FanJForm
public import Tile.Construction.Native.HomeA4Native
public import Tile.Construction.Intake.TailLaws
public import Tile.Construction.Intake.LaneExtra
public import Tile.Construction.Passes.Lift.Lift1J
public import Tile.Construction.Passes.Lift.Lift1RouteJ
public import Tile.Construction.Native.StringDecodeTables
public import Tile.Construction.Native.KeyParams
public import Tile.Construction.Native.KeysClaims
public import Tile.Construction.Native.RetLaunch
public import Tile.Construction.Native.SeedCerts
public import Tile.Construction.Native.Writers
public import Tile.Construction.Native.WritersFull
public import Tile.Construction.Native.WritersSound
public import Tile.Construction.Passes.Out.BtermLiftJ
public import Tile.Construction.Passes.Cbp.RawOffered
public import Tile.Construction.Seed.Input
public import Tile.Construction.Seed.InputsNative
public import Tile.Construction.Seed.RootedNative
public import Tile.Construction.Select.CertSel
public import Tile.Construction.Select.Origin
public import Tile.Construction.Select.Payload
public import Tile.Construction.Select.PubSound
public import Tile.Construction.Select.SiteIndex
public import Tile.Construction.Select.Sites
public import Tile.Construction.Select.TakeSites
public import Tile.Construction.Model.ServiceModel
public import Tile.Construction.Model.ServiceSeam
public import Tile.Construction.Take.AuthNative
public import Tile.Construction.Take.LastNative
public import Tile.Construction.Passes.Tdn.RouteJ
public import Tile.Construction.Passes.Tdn.StructJ
public import Tile.Construction.Travel.J
public import Tile.Construction.Model.Witness
public import Tile.Construction.Model.WordCodec
public import Tile.Construction.Native.RetentionHome
public import Tile.Construction.Native.RotationEquivariance
public import Tile.Construction.Model.Scale
public import Tile.Construction.Passes.Delay.StageGeometry
public import Tile.Construction.Passes.Fan.HeadConsumer
public import Tile.Construction.Passes.Fan.HeadForkSteps
public import Tile.Construction.Passes.Fan.HeadSegments
public import Tile.Construction.Passes.Fan.LowerWestConsumer
public import Tile.Construction.Passes.Fan.LowerWestRoute
public import Tile.Construction.Passes.Fan.MiddleForkLowerFibre
public import Tile.Construction.Passes.Fan.MiddleForkLowerStep
public import Tile.Construction.Passes.Fan.MiddleForkStep
public import Tile.Construction.Passes.Fan.MiddleSegmentFirst
public import Tile.Construction.Passes.Fan.MiddleSegmentIdentity
public import Tile.Construction.Passes.Fan.MiddleWestFullRoute
public import Tile.Construction.Passes.Fan.Positions
public import Tile.Construction.Passes.Fan.ReleaseGuideBlocker
public import Tile.Construction.Passes.Fan.ReleaseTailFork
public import Tile.Construction.Passes.Fan.SegmentSeparation
public import Tile.Construction.Passes.Fan.SegmentTranslation
public import Tile.Construction.Platform.TileNumbering
public import Tile.Construction.Seed.Inventory
public import Tile.Construction.Labels.StringReplaceCertificate
public import Tile.Construction.Travel.TdnJGeneric
public import Tile.Simulation.AnchorMacrostep
public import Tile.Simulation.CanonicalSimulation
public import Tile.Simulation.ConstructiveImageSound
public import Tile.Simulation.FreshBlockBond
public import Tile.Construction.Native.ZoneTable
public import Tile.Construction.Native.SelectClassifier

@[expose] public section



set_option autoImplicit false
set_option quotPrecheck false


namespace Tile.Construction.Native.DispData


open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Align.Chain (phaseT)
open Tile.Construction.Align.PaceJ (passParity)
open Tile.Construction.Passes.Fan.J (FanLawS refFanS)
open Tile.Construction.Passes.Fup.FanJForm (FupLaw refFup)
open Tile.Construction.Dispatch.PresenterChainA (fupRender cbpStationTile cbpKeyTile)
open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)
open Tile.Construction.Passes.Fan.Core (Bay)
open Tile.Construction.Passes.Fan.Driver (fanDriver)
open Tile.Construction.Passes.Fan.Route (headPoints segmentPiece)
open Tile.Construction.Passes.Fan.HeadSegments (headPositionNat)
open Tile.Construction.Passes.Fan.HeadForkSteps (gatePosition)
open Tile.Construction.Passes.Fan.ReleaseCut (releasePrefix)
open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute)


noncomputable section


abbrev FTile := PhysicalTile 3 Tile.Construction.Passes.Fup.PieceGenerated.Label
abbrev ATile := PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label
abbrev STile := PhysicalTile 3 String


variable {code : CanonicalTargetCode 2} {hcode : code.Valid}


abbrev CodeData :=
  R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode


variable {D : CodeData (code := code) (hcode := hcode)}


/-- Exception predicates are data; their safety and receiver laws are proofs. -/
structure Masks where
  XF : FTile → Direction 3 → Prop
  XA : ATile → Direction 3 → Prop

