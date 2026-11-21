/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Platform.PointwiseUniversalReduction
import Tile.Construction.Platform.PointwiseUniversal
import Tile.Construction.Platform.CanonicalCertificate
import Tile.Simulation.CanonicalMinimalSeed
import Tile.Construction.Platform.ExecutableCoverage
import Tile.Construction.Native.ExecutableCompiler
import TileFindings
import Tile.Construction.Platform.ExecutablePassParser
import Tile.Simulation.CanonicalSingletonRoot
import Tile.Construction.Platform.ExecutableScale
import Tile.Simulation.ProgramNormalization
import Tile.Simulation.PlatformSymbolTable
import Tile.Simulation.ProgramRowsAdequate
import Tile.Simulation.BoundedLengthSearch
import Tile.Simulation.IntPrimrec
import Tile.Construction.Seed.CarriedWordSelectionPrimrec
import Tile.Construction.Seed.CarriedWordPrimrec
import Tile.Construction.Native.ExecutableDecoder
import Tile.Construction.Seed.WordsPrimrec
import Tile.Construction.Native.ProgramSerialization
import Tile.Simulation.SeedListReplay
import Tile.Simulation.SeedListSearch
import Tile.Simulation.FiniteSeedGrow
import Tile.Simulation.BlockEnvelope
import Tile.Simulation.BlockEnvelopePrimrec
import Tile.Checker.GenStock

-- Generic library layers (library row of docs/refactor/ROOTS.md) that no other module imports;
-- listed here so that the default target compiles them.
import Tile.ATAM.AxialPublication
import Tile.ATAM.CertifiedRoute
import Tile.ATAM.CommitWitnessOccurrences
import Tile.ATAM.ConservativeExtension
import Tile.ATAM.FaceDecoration
import Tile.ATAM.FrontierThreeFace
import Tile.ATAM.GadgetSeeding
import Tile.ATAM.IndexedPositiveContinuation
import Tile.ATAM.PhysicalRowStepProducer
import Tile.ATAM.RelayRoute
import Tile.ATAM.SocketFamilyOwned
import Tile.ATAM.StrengthPointwise
import Tile.ATAM.TileOverlay
import Tile.Blocks.AnchorTag
import Tile.Blocks.CommitPatternFamily
import Tile.Checker.CutFaceSeal
import Tile.Checker.PackedRoute
import Tile.Gadgets.Competition.ClaimStep
import Tile.Gadgets.Competition.FourProbeReceipt.ReturnPlatformAdapter
import Tile.Gadgets.Competition.FourSideStart
import Tile.Gadgets.Composition.Seam
import Tile.Gadgets.Primitives.BitReader.Trace
import Tile.Gadgets.Primitives.BitReaderChain.Obstruction
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.Fibers
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReaderInventory
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptBridgeSeamAdapter
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnPlatformPortInversion
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.WriterInventory
import Tile.Gadgets.Primitives.CounterProbe.Protocol.PassAtlas
import Tile.Gadgets.Primitives.CounterProbe.Protocol.PortInversion
import Tile.Geometry.FiniteBox
import Tile.Simulation.AnchorErasureAudit
import Tile.Simulation.CanonicalCodeSeedAtValid
import Tile.Simulation.CanonicalOneHotCommitPattern
import Tile.Simulation.CommitFamilyProgramDecoder
import Tile.Simulation.CompilerProgramCertificate
import Tile.Simulation.FiberProgress
import Tile.Simulation.SlabConfined
import Tile.Simulation.SupportDichotomy
import Tile.Simulation.SupportedSidedBuild
import Tile.Simulation.TranslateReseed
