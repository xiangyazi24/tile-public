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
import Tile.Construction.Select.CarriedWordSelection
import Tile.Construction.Native.CommitDecoder
import Tile.Construction.Seed.MacroSeedDecode
import Tile.Construction.Seed.MacroSeedLane
import Tile.Construction.Native.ProbeTailLawU
import Tile.Construction.Native.RegionShallow
import Tile.Construction.Passes.Driver
import Tile.Construction.Select.BF0oSelect
import Tile.Construction.Select.BF1eSelect
import Tile.Construction.Select.BF1oSelect
import Tile.Construction.Select.BF2eSelect
import Tile.Construction.Select.BF2oSelect
import Tile.Construction.Select.BF3eSelect
import Tile.Construction.Select.BF3oSelect
import Tile.Construction.Select.OutTable
import Tile.Construction.Select.PhysicalCarriedWord
import Tile.Construction.Chain.ProbeCut
import Tile.Construction.Passes.Choice
import Tile.Construction.Passes.Declared
import Tile.Construction.Passes.Follow
import Tile.Construction.Passes.Fup.FanTables
import Tile.Construction.Passes.Fup.Stage
import Tile.Construction.Probe.Probe
import Tile.Construction.Probe.Instance
import Tile.Construction.Prefix.PrefixReader
import Tile.Construction.Prefix.ReaderTableData
import Tile.Construction.Race.Checks
import Tile.Construction.Race.Generated
import Tile.Construction.Race.Stock
import Tile.Construction.Return.WinnerReturnForced
import Tile.Construction.Return.Generated
import Tile.Construction.Return.Stock
import Tile.Construction.Passes.Shift
import Tile.Construction.Passes.Tdn.KSep
import Tile.Construction.Passes.RegionalCrossBlock
import Tile.Construction.Probe.WindowRunAppend
import Tile.Construction.Probe.WindowRunEffect
import Tile.Construction.Passes.Tdn.KCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Tile.Checker.FiniteSingletonRoute
import Tile.Checker.FinitePortIndexSort
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Tile.Checker.FiniteSeedCertificate
import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import Tile.Construction.Probe.GuideProducer
import Tile.Construction.Probe.RowLedger
import Tile.Construction.Probe.RowTransport
import Tile.Construction.Probe.RowsRegionalComplete
import Tile.Construction.Probe.SeamStartSafe
import Tile.Construction.Prefix.ReaderChainMaterial
import Tile.Construction.Prefix.ReaderEvenTemplates
import Tile.Construction.Prefix.ReaderOrder
import Tile.Construction.Prefix.ReaderRetFrame
import Tile.Construction.Prefix.ReaderStationSides
import Tile.Construction.Align.Chain
import Tile.Construction.Chain.CrossTdnPhysicalShape
import Tile.Construction.Chain.LiftOutBox
import Tile.Construction.Chain.TemplatesAll
import Tile.Construction.Passes.ChoiceTransport
import Tile.Construction.Native.ClaimFactsS4
import Tile.Construction.Seed.CodeBuilderSeed
import Tile.Construction.Native.CommitLegal
import Tile.Construction.Intake.DeliveryPayload
import Tile.Construction.Dispatch.PresenterChainA
import Tile.Construction.Family.FamNativeCentre
import Tile.Construction.Family.FamNativeIntake
import Tile.Construction.Passes.Fan.J
import Tile.Construction.Seed.ForeignLabelCensusHard
import Tile.Construction.Passes.Fup.FanJForm
import Tile.Construction.Native.HomeA4Native
import Tile.Construction.Intake.TailRuns
import Tile.Construction.Intake.LaneExtra
import Tile.Construction.Passes.Lift.Lift1J
import Tile.Construction.Passes.Lift.Lift1RouteJ
import Tile.Construction.Native.StringDecodeTables
import Tile.Construction.Native.KeyParams
import Tile.Construction.Native.KeysClaims
import Tile.Construction.Native.RetLaunch
import Tile.Construction.Native.SeedCerts
import Tile.Construction.Native.SelectClassifier
import Tile.Construction.Native.Writers
import Tile.Construction.Native.WritersFull
import Tile.Construction.Native.WritersSound
import Tile.Construction.Passes.Out.BtermLiftJ
import Tile.Construction.Passes.Cbp.RawOffered
import Tile.Construction.Seed.Input
import Tile.Construction.Seed.InputsNative
import Tile.Construction.Seed.RootedNative
import Tile.Construction.Select.CertSel
import Tile.Construction.Select.Origin
import Tile.Construction.Select.Payload
import Tile.Construction.Select.PubSound
import Tile.Construction.Select.SiteIndex
import Tile.Construction.Select.Sites
import Tile.Construction.Select.TakeSites
import Tile.Construction.Model.ServiceModel
import Tile.Construction.Model.ServiceSeam
import Tile.Construction.Take.AuthNative
import Tile.Construction.Take.LastNative
import Tile.Construction.Passes.Tdn.RouteJ
import Tile.Construction.Passes.Tdn.StructJ
import Tile.Construction.Travel.J
import Tile.Construction.Model.Witness
import Tile.Construction.Model.WordCodec
import Tile.Construction.Native.ZoneTable
import Tile.Construction.Native.RetentionHome
import Tile.Construction.Native.RotationEquivariance
import Tile.Construction.Model.Scale
import Tile.Construction.Passes.Delay.StageGeometry
import Tile.Construction.Passes.Fan.Driver
import Tile.Construction.Passes.Fan.HeadConsumer
import Tile.Construction.Passes.Fan.HeadFibre
import Tile.Construction.Passes.Fan.HeadForkSteps
import Tile.Construction.Passes.Fan.HeadSegments
import Tile.Construction.Passes.Fan.LowerWestRoute
import Tile.Construction.Passes.Fan.MiddleForkLowerFibre
import Tile.Construction.Passes.Fan.MiddleForkLowerStep
import Tile.Construction.Passes.Fan.MiddleForkStep
import Tile.Construction.Passes.Fan.MiddleSegmentFirst
import Tile.Construction.Passes.Fan.MiddleSegmentIdentity
import Tile.Construction.Passes.Fan.MiddleWestFullRoute
import Tile.Construction.Passes.Fan.ReleaseForkBranch
import Tile.Construction.Passes.Fan.ReleaseTailFork
import Tile.Construction.Passes.Fan.SegmentSeparation
import Tile.Construction.Passes.Fan.SegmentTranslation
import Tile.Construction.FrameZero.ApexSeamCatalogProduction
import Tile.Construction.Native.ProbeTailStringPrefix
import Tile.Construction.Platform.TileNumbering
import Tile.Construction.Seed.Inventory
import Tile.Construction.Labels.StringReplaceCertificate
import Tile.Construction.Travel.TdnJGeneric
import Tile.Simulation.AnchorMacrostep
import Tile.Simulation.CanonicalSimulation
import Tile.Simulation.ConstructiveImageSound
import Tile.Simulation.FreshBlockBond
import Tile.Construction.Family.ExemptWorld
import Tile.Construction.Native.RotatedRef
import Tile.Construction.Native.DispData

open Tile.Construction.Native.DispData (FTile ATile STile CodeData Masks)
set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.DispDataPB

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro)
open Tile.Construction.Passes.Fup.FanJForm (FupLaw refFup)
open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced seedClosure)
open Tile.Construction.Native.RotatedRef
  (FaceRel SpellFaithful faceMap faceRel_faceMap)
open Tile.Construction.Passes.Fan.Core (Parity Bay)
open Tile.Construction.Passes.Fan.Driver (fanDriver)
open Tile.Construction.Passes.Fan.Station (stationFamily mem_stationFamily_stock_iff)
open Tile.Construction.Passes.Fan.Route (headPoints segmentPiece)
open Tile.Construction.Passes.Fan.StructuralRouteRoles (routeRoleFamily)
open Tile.Construction.Passes.Fan.StructuralRouteCoverage (role_mem tailPiece_mem segmentPiece_mem)
open Tile.Construction.Passes.Fan.HeadSegments (headPositionNat)
open Tile.Construction.Passes.Fan.HeadRanges (headMoveNat)
open Tile.Construction.Passes.Fan.HeadForkSteps (gatePosition)
open Tile.Construction.Passes.Fan.ReleaseCut (releasePrefix)
open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute westMoveNat)
open Tile.Construction.Passes.Fan.LowerSteps (lowerMoveNat)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
variable {D : CodeData (code := code) (hcode := hcode)}

/-! Face rotation and the unchanged installed String alphabet. -/

def unturnRender {L : Type} (q : QuarterTurn)
    (f : PhysicalTile 3 L → STile) (t : PhysicalTile 3 L) : STile :=
  rotateTile q.inverse (f t)

@[simp] theorem turn_unturn {L : Type} (q : QuarterTurn)
    (f : PhysicalTile 3 L → STile) (t : PhysicalTile 3 L) :
    rotateTile q (unturnRender q f t) = f t := by
  simpa only [unturnRender, QuarterTurn.inverse_inverse] using
    rotateTile_inverse q.inverse (f t)

/-! The unconditional word-size and FAN source-generator facts. -/

/-- The FUP schedule still needs source membership and shared-tile exclusion. -/
theorem fup_owned_of_ref {t : FTile} (ht : t ∈ refFup.tileSet)
    (hn : t ∉ Tile.Construction.Passes.Fup.Restrict.excludedTiles) : t ∈
        Tile.Construction.Passes.Fup.Restrict.fupFamily.stock := by
  rw [Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
      Tile.Construction.Family.Family.stock_ofFinset]
  exact Finset.mem_sdiff.mpr ⟨ht, hn⟩

/-! Exact residual installation and whole-platform census premises. -/

/-! All offsets below are source offsets. No world-space FAN increment. -/

/-! NativePieces for a WORLD prefix and a PULLED-BACK dispatch tail. -/

/-- A CBP station-source or keyed-route-source generator **of the installed side `side`**,
rendered in its CBP frame (`CbpSourceTile` with the side fixed). -/
def CbpSourceTileS (side : Fin 4) (t : STile) : Prop :=
  (∃ i : (Tile.Construction.Family.Select.stationStringFamily side).Index,
      t = Tile.Construction.Dispatch.PresenterChainA.cbpStationTile side i) ∨
    (∃ i : Tile.Construction.Family.SelectKeyedRoute.Index,
      t = Tile.Construction.Dispatch.PresenterChainA.cbpKeyTile side i)

/-- A side-`side` CBP source tile is in the installed `.cbp side` stock. -/
theorem CbpSourceTileS.mem {side : Fin 4} {t : STile} (h : CbpSourceTileS side t) :
    t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).stock := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Tile.Construction.Dispatch.PresenterChainA.cbpStationTile_mem side i
  · exact Tile.Construction.Dispatch.PresenterChainA.cbpKeyTile_mem side i

/-! A PB-aware ChainAInput with the same toChain/clean consumer interface. -/

/-! Concrete factory: native ALIGN/PACE prefix, corrected pushed tail. -/

end Tile.Construction.Native.DispDataPB
end
