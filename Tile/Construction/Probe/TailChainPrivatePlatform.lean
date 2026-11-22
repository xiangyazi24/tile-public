/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailChainPrivateClass
import Tile.ATAM.FiniteRun
import Tile.ATAM.GlueLift
import Tile.ATAM.InventoryExtension
import Tile.ATAM.PrivateBondTable
import Tile.ATAM.SpatialBlock
import Tile.ATAM.System
import Tile.ATAM.Terminal
import Tile.ATAM.TranslateForcedPrefix
import Tile.Checker.FiniteSingletonRouteEffect
import Tile.Checker.FiniteSingletonRouteRegional
import Tile.Checker.IndexTree
import Tile.Checker.PhysicalBonds
import Tile.Checker.ReceiverExtension
import Tile.Checker.RouteExposedReceiverTransport
import Tile.Checker.RouteTransport
import Tile.Gadgets.Competition.PinwheelQuadrant
import Tile.Gadgets.Competition.SerialUnionFrontier
import Tile.Geometry.Direction
import Tile.Geometry.Position
import Tile.Construction.Probe.TailOwnPlatform
import Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial
import Tile.Construction.Native.ProbeTailLawU
import Tile.Construction.Passes.Driver
import Tile.Construction.Chain.ProbeCut
import Tile.Construction.Passes.Declared
import Tile.Construction.Probe.Probe
import Tile.Construction.Probe.Reset
import Tile.Construction.Race.Checks
import Tile.Construction.Race.Generated
import Tile.Construction.Race.Stock
import Tile.Construction.Return.Generated
import Tile.Construction.Return.Stock
import Tile.Construction.Probe.RowChain
import Tile.Construction.Probe.RowLedger
import Tile.Construction.Probe.RowReset
import Tile.Construction.Probe.RowTransport
import Tile.Construction.Probe.RowsAllCuts
import Tile.Construction.Probe.RowsRegionalComplete
import Tile.Construction.Probe.ScheduleIdx
import Tile.Construction.Prefix.StringLo3
import Tile.Construction.Prefix.ReaderStockOK
import Tile.Construction.Prefix.ReaderRetFrame
import Tile.Construction.Native.ClaimFactsS4
import Tile.Construction.Family.ExemptWorld
import Tile.Construction.Family.FamNativeIntake
import Tile.Construction.Intake.TailConcrete
import Tile.Construction.Intake.TailLaws
import Tile.Construction.Prefix.NativeSpell
import Tile.Construction.Prefix.ReaderCensus
import Tile.Construction.Probe.SpellFaithful3
import Tile.Construction.Prefix.ProbeTailForkReplacementDesign
import Tile.Construction.FrameZero.ApexSeamRepair
import Tile.Construction.Race.Race55SourcePorts
import Tile.Construction.FrameZero.String

/-! The actual installed receiver search for a private CHAIN label reduces to
Z10B, Q6E and F frames. Eighteen catalogue schemas are excluded by their source
grammars. The three residual families remain explicit; no ownership, F absence,
source fibre singleton, or chronological route assertion is assumed here. -/
set_option autoImplicit false
namespace Tile.Construction.Probe.TailChainPrivatePlatform
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls Residual)
open Tile.Construction.Probe.TailOwnPlatform (Inv InstInv OnPlatform inst)
open Tile.Construction.FrameZero.ProbeTailOwnFibre (Recv turn)
open Tile.Construction.Prefix.EvenSourceLabels (Closed)
open Tile.Construction.Model.Witness (R5CodeData)

/-- Appending a frozen-frame suffix preserves the private CHAIN prefix. -/
theorem framed_class (j : Fin 4) (l : String) (hl : ChainCls l) :
    ChainCls (Tile.Construction.Frames.Frozen.label j l) :=
  Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hl
      (Tile.Construction.Frames.Frozen.suffix j)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Probe.TailChainPrivatePlatform