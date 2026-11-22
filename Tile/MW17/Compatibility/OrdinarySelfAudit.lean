/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Compatibility.BindingGraph
import Tile.MW17.Compatibility.Foundations
import Tile.MW17.Compatibility.Ordinary.ATAM_BindingConnected
import Tile.MW17.Compatibility.Ordinary.ATAM_Bonded
import Tile.MW17.Compatibility.Ordinary.ATAM_CutFace
import Tile.MW17.Compatibility.Ordinary.ATAM_CutHasWeightAtLeast
import Tile.MW17.Compatibility.Ordinary.ATAM_EnabledAt
import Tile.MW17.Compatibility.Ordinary.ATAM_GluePhysics_bond
import Tile.MW17.Compatibility.Ordinary.ATAM_GluePhysics_interactionLaw
import Tile.MW17.Compatibility.Ordinary.ATAM_GluePort
import Tile.MW17.Compatibility.Ordinary.ATAM_IsAssembly
import Tile.MW17.Compatibility.Ordinary.ATAM_NontrivialCut
import Tile.MW17.Compatibility.Ordinary.ATAM_PositiveBond
import Tile.MW17.Compatibility.Ordinary.ATAM_PositiveRouteStep
import Tile.MW17.Compatibility.Ordinary.ATAM_RawAssembly
import Tile.MW17.Compatibility.Ordinary.ATAM_Stable
import Tile.MW17.Compatibility.Ordinary.ATAM_System_AddsOne
import Tile.MW17.Compatibility.Ordinary.ATAM_System_CanAttach
import Tile.MW17.Compatibility.Ordinary.ATAM_System_FiniteProduces
import Tile.MW17.Compatibility.Ordinary.ATAM_System_IsLegalAssembly
import Tile.MW17.Compatibility.Ordinary.ATAM_System_OmegaProduces
import Tile.MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence
import Tile.MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_limitRaw
import Tile.MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_limitState
import Tile.MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_toOmegaChain
import Tile.MW17.Compatibility.Ordinary.ATAM_System_OneStep
import Tile.MW17.Compatibility.Ordinary.ATAM_System_OneStep_event
import Tile.MW17.Compatibility.Ordinary.ATAM_System_PaperNoncooperative
import Tile.MW17.Compatibility.Ordinary.ATAM_System_PlacementRun_placedSupport
import Tile.MW17.Compatibility.Ordinary.ATAM_System_Produces
import Tile.MW17.Compatibility.Ordinary.ATAM_System_Producible
import Tile.MW17.Compatibility.Ordinary.ATAM_System_RawProduces
import Tile.MW17.Compatibility.Ordinary.ATAM_System_RawProducible
import Tile.MW17.Compatibility.Ordinary.ATAM_System_RawTerminal
import Tile.MW17.Compatibility.Ordinary.ATAM_System_SeedBondPath
import Tile.MW17.Compatibility.Ordinary.ATAM_System_SeedBondReachable
import Tile.MW17.Compatibility.Ordinary.ATAM_System_State
import Tile.MW17.Compatibility.Ordinary.ATAM_System_TemperatureOne
import Tile.MW17.Compatibility.Ordinary.ATAM_System_Terminal
import Tile.MW17.Compatibility.Ordinary.ATAM_System_attachState
import Tile.MW17.Compatibility.Ordinary.ATAM_System_dynamics
import Tile.MW17.Compatibility.Ordinary.ATAM_System_frontier
import Tile.MW17.Compatibility.Ordinary.ATAM_System_placementOfNode
import Tile.MW17.Compatibility.Ordinary.ATAM_System_producibleAssemblies
import Tile.MW17.Compatibility.Ordinary.ATAM_System_seedState
import Tile.MW17.Compatibility.Ordinary.ATAM_System_terminalAssemblies
import Tile.MW17.Compatibility.Ordinary.ATAM_System_tileFrontier
import Tile.MW17.Compatibility.Ordinary.ATAM_ThresholdRouteStep
import Tile.MW17.Compatibility.Ordinary.ATAM_TileType
import Tile.MW17.Compatibility.Ordinary.ATAM_UsesOnly
import Tile.MW17.Compatibility.Ordinary.ATAM_attachmentStrength
import Tile.MW17.Compatibility.Ordinary.ATAM_bondStrength
import Tile.MW17.Compatibility.Ordinary.ATAM_contribution
import Tile.MW17.Compatibility.Ordinary.ATAM_faceStrength
import Tile.MW17.Compatibility.Ordinary.Blocks_Content
import Tile.MW17.Compatibility.Ordinary.Blocks_InteriorStep
import Tile.MW17.Compatibility.Ordinary.Blocks_MapsCleanlyTo
import Tile.MW17.Compatibility.Ordinary.Blocks_NearRepresented
import Tile.MW17.Compatibility.Ordinary.Blocks_OccupiedBlock
import Tile.MW17.Compatibility.Ordinary.Blocks_Offset_abbrev
import Tile.MW17.Compatibility.Ordinary.Blocks_OriginPinned
import Tile.MW17.Compatibility.Ordinary.Blocks_Representation_EmptyUndefined
import Tile.MW17.Compatibility.Ordinary.Blocks_Representation_MapsCleanly
import Tile.MW17.Compatibility.Ordinary.Blocks_Representation_represented
import Tile.MW17.Compatibility.Ordinary.Blocks_WithinOneFace
import Tile.MW17.Compatibility.Ordinary.Blocks_blockIndex
import Tile.MW17.Compatibility.Ordinary.Blocks_cellOf
import Tile.MW17.Compatibility.Ordinary.Blocks_extract
import Tile.MW17.Compatibility.Ordinary.Blocks_offsetInt
import Tile.MW17.Compatibility.Ordinary.Blocks_origin
import Tile.MW17.Compatibility.Ordinary.Blocks_scaleInt
import Tile.MW17.Compatibility.Ordinary.Blocks_scaleVector
import Tile.MW17.Compatibility.Ordinary.Configuration_Compatible
import Tile.MW17.Compatibility.Ordinary.Configuration_HasValue
import Tile.MW17.Compatibility.Ordinary.Configuration_IsSubconfiguration
import Tile.MW17.Compatibility.Ordinary.Configuration_OmegaChain_limit
import Tile.MW17.Compatibility.Ordinary.Configuration_Vacant
import Tile.MW17.Compatibility.Ordinary.Configuration_baseOverlay
import Tile.MW17.Compatibility.Ordinary.Configuration_empty
import Tile.MW17.Compatibility.Ordinary.Configuration_join
import Tile.MW17.Compatibility.Ordinary.Configuration_place
import Tile.MW17.Compatibility.Ordinary.Configuration_runPlacements
import Tile.MW17.Compatibility.Ordinary.Configuration_support
import Tile.MW17.Compatibility.Ordinary.Configuration_translate
import Tile.MW17.Compatibility.Ordinary.Geometry_Adjacent
import Tile.MW17.Compatibility.Ordinary.Geometry_AxisSign_coefficient
import Tile.MW17.Compatibility.Ordinary.Geometry_AxisSign_opposite
import Tile.MW17.Compatibility.Ordinary.Geometry_ConnectedWithin
import Tile.MW17.Compatibility.Ordinary.Geometry_Direction_equivProd
import Tile.MW17.Compatibility.Ordinary.Geometry_Direction_opposite
import Tile.MW17.Compatibility.Ordinary.Geometry_Direction_step
import Tile.MW17.Compatibility.Ordinary.Geometry_Face_neighbor
import Tile.MW17.Compatibility.Ordinary.Geometry_Position_origin
import Tile.MW17.Compatibility.Ordinary.Geometry_Position_translate
import Tile.MW17.Compatibility.Ordinary.Geometry_RestrictedEdge
import Tile.MW17.Compatibility.Ordinary.Geometry_Window
import Tile.MW17.Compatibility.Ordinary.Geometry_manhattanDist
import Tile.MW17.Compatibility.Ordinary.Model_Dynamics_FiniteProduces
import Tile.MW17.Compatibility.Ordinary.Model_Dynamics_Produces
import Tile.MW17.Compatibility.Ordinary.Model_Dynamics_Terminal
import Tile.MW17.Compatibility.Ordinary.Simulation_AllATAM
import Tile.MW17.Compatibility.Ordinary.Simulation_FiniteSeedTemperatureOneATAM
import Tile.MW17.Compatibility.Ordinary.Simulation_SingletonSeedTemperatureOneATAM
import Tile.MW17.Compatibility.Ordinary.Simulation_TemperatureOneATAM
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

open MW17.Compatibility

run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.SeedBondReachable
            ``Tile.ATAM.System.mw17Literal_SeedBondReachable
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.SeedBondPath
            ``Tile.ATAM.System.mw17Literal_SeedBondPath
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.faceStrength
            ``Tile.ATAM.mw17Literal_faceStrength
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.PositiveBond
            ``Tile.ATAM.mw17Literal_PositiveBond
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.Bonded ``Tile.ATAM.mw17Literal_Bonded
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.BindingConnected
            ``Tile.ATAM.mw17Literal_BindingConnected
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.PlacementRun.placedSupport
            ``Tile.ATAM.System.PlacementRun.mw17Literal_placedSupport
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.GluePort ``Tile.ATAM.mw17Literal_GluePort
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.GluePhysics.bond
            ``Tile.ATAM.GluePhysics.mw17Literal_bond
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.GluePhysics.interactionLaw
            ``Tile.ATAM.GluePhysics.mw17Literal_interactionLaw
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.RawAssembly
            ``Tile.ATAM.mw17Literal_RawAssembly
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.contribution
            ``Tile.ATAM.mw17Literal_contribution
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.attachmentStrength
            ``Tile.ATAM.mw17Literal_attachmentStrength
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.EnabledAt ``Tile.ATAM.mw17Literal_EnabledAt
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.PositiveRouteStep
            ``Tile.ATAM.mw17Literal_PositiveRouteStep
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.ThresholdRouteStep
            ``Tile.ATAM.mw17Literal_ThresholdRouteStep
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.placementOfNode
            ``Tile.ATAM.System.mw17Literal_placementOfNode
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.OmegaSequence
            ``Tile.ATAM.System.mw17Literal_OmegaSequence
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.OmegaSequence.toOmegaChain
            ``Tile.ATAM.System.OmegaSequence.mw17Literal_toOmegaChain
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.OmegaSequence.limitRaw
            ``Tile.ATAM.System.OmegaSequence.mw17Literal_limitRaw
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.OmegaSequence.limitState
            ``Tile.ATAM.System.OmegaSequence.mw17Literal_limitState
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.OmegaProduces
            ``Tile.ATAM.System.mw17Literal_OmegaProduces
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.Produces
            ``Tile.ATAM.System.mw17Literal_Produces
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.CutFace ``Tile.ATAM.mw17Literal_CutFace
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.NontrivialCut
            ``Tile.ATAM.mw17Literal_NontrivialCut
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.CutHasWeightAtLeast
            ``Tile.ATAM.mw17Literal_CutHasWeightAtLeast
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.Stable ``Tile.ATAM.mw17Literal_Stable
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.UsesOnly ``Tile.ATAM.mw17Literal_UsesOnly
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.IsLegalAssembly
            ``Tile.ATAM.System.mw17Literal_IsLegalAssembly
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.State
            ``Tile.ATAM.System.mw17Literal_State
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.seedState
            ``Tile.ATAM.System.mw17Literal_seedState
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.AddsOne
            ``Tile.ATAM.System.mw17Literal_AddsOne
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.OneStep
            ``Tile.ATAM.System.mw17Literal_OneStep
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.dynamics
            ``Tile.ATAM.System.mw17Literal_dynamics
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.FiniteProduces
            ``Tile.ATAM.System.mw17Literal_FiniteProduces
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.TemperatureOne
            ``Tile.ATAM.System.mw17Literal_TemperatureOne
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.PaperNoncooperative
            ``Tile.ATAM.System.mw17Literal_PaperNoncooperative
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.CanAttach
            ``Tile.ATAM.System.mw17Literal_CanAttach
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.attachState
            ``Tile.ATAM.System.mw17Literal_attachState
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.Producible
            ``Tile.ATAM.System.mw17Literal_Producible
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.frontier
            ``Tile.ATAM.System.mw17Literal_frontier
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.tileFrontier
            ``Tile.ATAM.System.mw17Literal_tileFrontier
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.Terminal
            ``Tile.ATAM.System.mw17Literal_Terminal
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.TileType ``Tile.ATAM.mw17Literal_TileType
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.bondStrength
            ``Tile.ATAM.mw17Literal_bondStrength
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.OneStep.event
            ``Tile.ATAM.System.OneStep.mw17Literal_event
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.IsAssembly ``Tile.ATAM.mw17Literal_IsAssembly
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.empty
            ``Tile.Configuration.mw17Literal_empty
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.support
            ``Tile.Configuration.mw17Literal_support
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.HasValue
            ``Tile.Configuration.mw17Literal_HasValue
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.Vacant
            ``Tile.Configuration.mw17Literal_Vacant
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.IsSubconfiguration
            ``Tile.Configuration.mw17Literal_IsSubconfiguration
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.Compatible
            ``Tile.Configuration.mw17Literal_Compatible
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.join
            ``Tile.Configuration.mw17Literal_join
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.baseOverlay
            ``Tile.Configuration.mw17Literal_baseOverlay
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.place
            ``Tile.Configuration.mw17Literal_place
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.runPlacements
            ``Tile.Configuration.mw17Literal_runPlacements
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.translate
            ``Tile.Configuration.mw17Literal_translate
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration.OmegaChain.limit
            ``Tile.Configuration.OmegaChain.mw17Literal_limit
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.WithinOneFace
            ``Tile.Blocks.mw17Literal_WithinOneFace
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.OccupiedBlock
            ``Tile.Blocks.mw17Literal_OccupiedBlock
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.OriginPinned
            ``Tile.Blocks.mw17Literal_OriginPinned
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.NearRepresented
            ``Tile.Blocks.mw17Literal_NearRepresented
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.MapsCleanlyTo
            ``Tile.Blocks.mw17Literal_MapsCleanlyTo
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.Representation.MapsCleanly
            ``Tile.Blocks.Representation.mw17Literal_MapsCleanly
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.Content ``Tile.Blocks.mw17Literal_Content
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.extract ``Tile.Blocks.mw17Literal_extract
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.Offset ``Tile.Blocks.mw17Literal_Offset
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.scaleInt ``Tile.Blocks.mw17Literal_scaleInt
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.blockIndex
            ``Tile.Blocks.mw17Literal_blockIndex
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.offsetInt
            ``Tile.Blocks.mw17Literal_offsetInt
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.origin ``Tile.Blocks.mw17Literal_origin
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.cellOf ``Tile.Blocks.mw17Literal_cellOf
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.scaleVector
            ``Tile.Blocks.mw17Literal_scaleVector
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.InteriorStep
            ``Tile.Blocks.mw17Literal_InteriorStep
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.Representation.EmptyUndefined
            ``Tile.Blocks.Representation.mw17Literal_EmptyUndefined
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.Representation.represented
            ``Tile.Blocks.Representation.mw17Literal_represented
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.AxisSign.coefficient
            ``Tile.Geometry.AxisSign.mw17Literal_coefficient
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.AxisSign.opposite
            ``Tile.Geometry.AxisSign.mw17Literal_opposite
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Direction.equivProd
            ``Tile.Geometry.Direction.mw17Literal_equivProd
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Direction.step
            ``Tile.Geometry.Direction.mw17Literal_step
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Direction.opposite
            ``Tile.Geometry.Direction.mw17Literal_opposite
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Face.neighbor
            ``Tile.Geometry.Face.mw17Literal_neighbor
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Adjacent
            ``Tile.Geometry.mw17Literal_Adjacent
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.manhattanDist
            ``Tile.Geometry.mw17Literal_manhattanDist
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Position.origin
            ``Tile.Geometry.Position.mw17Literal_origin
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Position.translate
            ``Tile.Geometry.Position.mw17Literal_translate
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.RestrictedEdge
            ``Tile.Geometry.mw17Literal_RestrictedEdge
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.ConnectedWithin
            ``Tile.Geometry.mw17Literal_ConnectedWithin
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Window ``Tile.Geometry.mw17Literal_Window
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Model.Dynamics.FiniteProduces
            ``Tile.Model.Dynamics.mw17Literal_FiniteProduces
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Model.Dynamics.Produces
            ``Tile.Model.Dynamics.mw17Literal_Produces
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Model.Dynamics.Terminal
            ``Tile.Model.Dynamics.mw17Literal_Terminal
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Simulation.AllATAM
            ``Tile.Simulation.mw17Literal_AllATAM
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Simulation.TemperatureOneATAM
            ``Tile.Simulation.mw17Literal_TemperatureOneATAM
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Simulation.FiniteSeedTemperatureOneATAM
            ``Tile.Simulation.mw17Literal_FiniteSeedTemperatureOneATAM
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Simulation.SingletonSeedTemperatureOneATAM
            ``Tile.Simulation.mw17Literal_SingletonSeedTemperatureOneATAM
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.RawProduces
            ``Tile.ATAM.System.mw17Literal_RawProduces
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.RawProducible
            ``Tile.ATAM.System.mw17Literal_RawProducible
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.RawTerminal
            ``Tile.ATAM.System.mw17Literal_RawTerminal
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.producibleAssemblies
            ``Tile.ATAM.System.mw17Literal_producibleAssemblies
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.terminalAssemblies
            ``Tile.ATAM.System.mw17Literal_terminalAssemblies
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Configuration
            ``MW17.Compatibility.frozenConfiguration
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Position
            ``MW17.Compatibility.frozenPosition
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.bindingGraph
            ``Tile.ATAM.mw17FrozenBindingGraph
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.bindingGraph
            ``Tile.ATAM.mw17AdaptedBindingGraph
run_cmd assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.bindingGraph
            ``MW17.Compatibility.FrozenGraphView.toNative

namespace MW17.Compatibility.SelfAuditRegression
def native (n : Nat) := n + 1
def freshGood (n : Nat) := n + 1
def freshBad.helper (n : Nat) := native n
def freshBad (n : Nat) := freshBad.helper n
run_cmd assertLiteralOrdinaryNoNativeSelf ``native ``freshGood
run_cmd do
  discard <| Lean.getConstInfo ``native
  discard <| Lean.getConstInfo ``freshBad
  discard <| Lean.getConstInfo ``freshBad.helper
  let mut rejected := false
  try
    assertLiteralOrdinaryNoNativeSelf ``native ``freshBad
  catch error =>
    rejected := true
    Lean.logInfo m!"EXPECTED_OWN_NATIVE_REJECTION {error.toMessageData}"
  unless rejected do throwError "native-own capture in a fresh-owned auxiliary was accepted"
end MW17.Compatibility.SelfAuditRegression
