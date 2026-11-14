/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5CertSelNativeProved
import Tile.Section4.Round3.R5DispEnvTail
import Tile.Section4.Round3.R5WorldAtActCensusZ10B
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false
set_option quotPrecheck false

namespace Tile.Section4.Round3.FaceLabels

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Slot World Serves)
open Tile.Section4.U4
open Tile.Section4.U4.CDprimeStructural (Port)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)
open Tile.Section4.Round3.R5NativeWriters (handOwn)
open Tile.Section4.Round3.R5ServiceInstallLayout (destination)

noncomputable section

/-! Exact native-glue label identities. These are *face-sensitive*: only
the source's f.opposite and the candidate's f can bond. -/

/-- The apex is structural: the reset/edge/centre heads have no BF
namespace and are no keyed FUP/LFT launch. -/
theorem apex_tile_inert (s : Fin 4) (p : Bool) (k : Fin 55) :
    R5WorldAtActCensus.TileInert
      (R5IntakeTailConcrete.apexTile s p k) :=
  R5WorldAtActCensus.apexTile_inert s p k


end
end Tile.Section4.Round3.FaceLabels

#print axioms Tile.Section4.Round3.FaceLabels.apex_tile_inert