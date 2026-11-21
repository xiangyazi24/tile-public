/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.StationChain

@[expose] public section

/-! Source station bonds, independent of the numeric station certificate: the typed station is a
chain of shared nonterminal labels (`station_chain`) and its fork reaches the next station's reader
(`station_next_reader`). The same facts are proved inside `Tile.Construction.Probe.ForwardChain`, which
imports the station route through `Tile.Construction.Probe.Probe` and so cannot be imported by it. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeForwardBonds
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeReader (Label physicalSpell labelSpell)
open Tile.Construction.Probe.StationChain (FLink NonTerm)
open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.ProbeTailRoutePt
  (cp nbr_xp nbr_xm nbr_yp nbr_ym nbr_zp nbr_zm)
open Tile.Construction.Prefix.ProbeTailRouteProbeGeom
open Tile.Construction.Probe.TailRouteProbeDecoder
open Tile.Construction.FrameZero.ProbeTailRouteProbeChain
open Tile.Construction.Probe.StationChain
open Tile.Construction.Prefix.ProbeState (State step)
open Tile.Construction.Prefix.ProbeReader
  (Parity Label transition rawTile readerPiece readerPos)
open Tile.Construction.Prefix.ProbeStore
  (tile2 startTile startSecondTile bridgeStartTile northCornerTile
   northRunCount sourceStartY sourceStoreY storeX start_to_store)
open Tile.Construction.Prefix.ProbeStationShift
  (storeBridge returnBridge store_bridge_bond)
open Tile.Construction.Prefix.ProbeNativeReturn
  (returnPoints evenReturnPoints oddReturnPoints)
open Tile.Construction.Prefix.ProbeGuide
  (guideTile guidePiece thisPoint incoming outgoing guide_port_match)
open Tile.Construction.Prefix.ProbeStation
  (forkTile stationPiece fork_guide_bond fork_launch_port)


attribute [local simp] opp_xp opp_xm opp_yp opp_ym opp_zp opp_zm

private structure Span (xs : List TMove) (a z : TMove) : Prop where
  chain : List.IsChain FLink xs
  head : xs.head? = some a
  last : xs.getLast? = some z


private theorem Span.one (a : TMove) : Span [a] a a :=
  ⟨List.isChain_singleton a, rfl, rfl⟩


private def sa (p : Parity) (s : State) (b : Bool) : TMove :=
  (pos 0 (sourceStartY b) 0, startTile p s b)


/-! The start and terminal contain only a fixed number of two-label tiles. -/


/-! The return path: no unfolding of its internal point census. -/


/-! The LO tail and the guide. -/


end Tile.Construction.Prefix.ProbeForwardBonds
