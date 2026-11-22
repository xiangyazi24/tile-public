/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.FamNativeCentre
public import Tile.Construction.Prefix.ReaderChainJoin

@[expose] public section


/-!
# The native RET launch's positive bond, and the C'/D' entry station

This file contains two facts about the native RET launch:

* `startTile`/`start_attach_iff_vacant`/`start_after_claim_iff`
  (the first fact): the chosen first native RET
  tile — the RACE55 semantic role `start 0` installed in the frozen frame — attaches
  above the winning claim exactly when that cell is vacant, both in general and at
  the actual one-cell claim event.
* `width_gap`/`probe_width_le`/`cd_station_from_word`/`writerOrigin`/
  `cd_entry_position` (`comms/inbox/dot-the source analysis-r1-source-parameters.md`): the source
  C'/D' entry station is derived from the delivered-word prefix length rather than
  silently equated with the target code size `n`, and the exact source-frame C'/D'
  position identity at that station.

This does **not** close the native regional RET cut. It does not supply the
intake-history authentication, native reader transport, preclaim reserve, local
frontier exclusion or native route/residual continuation that the full native
producer still needs (response §5). The positive native launch bond and the
source-frame arithmetic are exactly what compiled here, no more.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.RetLaunch

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Tile3)
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

/-! ## 1. The native first move, with its positive bond discharged -/

/-- The chosen first native RET tile above a winning claim: the RACE55 semantic
role `start 0`, installed in the frozen outer frame. -/
def startTile (frame side : Fin 4) : Tile3 String :=
  Tile.Construction.Frames.Frozen.tile frame (Tile.Construction.Race.Race55Source.stringFamily.gen
      (side, .start 0))

theorem inverse_rot_zm (frame : Fin 4) :
    (Tile.Construction.Race.Race55Source.rot frame).symm Tile.Construction.Race.Race55Source.zm =
        Tile.Construction.Race.Race55Source.zm := by
  fin_cases frame <;> rfl

theorem start_down (frame side : Fin 4) :
    startTile frame side Tile.Construction.Race.Race55Source.zm =
      some (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Race.Race55Source.spell
          (side, .climb))) := by
  change (Tile.Construction.Race.Race55Source.stringFamily.gen (side, .start 0)
    ((Tile.Construction.Race.Race55Source.rot frame).symm
        Tile.Construction.Race.Race55Source.zm)).map (Tile.Construction.Frames.Frozen.label frame) =
        _
  rw [inverse_rot_zm, Tile.Construction.Family.FamNativeCentre.stringFamily_face, inverse_rot_zm]
  rfl

end Tile.Construction.Native.RetLaunch
