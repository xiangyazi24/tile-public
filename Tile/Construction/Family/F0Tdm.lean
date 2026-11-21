/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdm.Core
public import Tile.Construction.Family.Frames
public import Tile.Checker.TreeStock

@[expose] public section


/-!
The bounded source parameters for the TDM branch of
`design-round4/B/lift.py:f0_parts4`. The source loops over three copy passes,
two modes, two parities, and one to five stations. It enumerates one or two
seed bits, prepends a true bit, truncates to the station count, then pads with
false bits. Consequently some seed choices intentionally give the same word.

This module records that source word and the already established formulaic
TDM guide/control spelling. It does not yet construct the complete physical
`lift_pass` tiles or assert a String stock identity.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.Core

/-- One iteration of the exact TDM source loops. The `Fin` seed ranks the
`itertools.product((0,1), repeat=min(n,2))` bit vectors in Python order. -/
structure TdmParam where
  pass : Pass
  mode : Mode
  parity : Parity
  n0 : Fin 5
  seed : Fin (2 ^ Nat.min (n0.val + 1) 2)
  deriving Fintype

/-- Exact String spelling of a TDM guide connector after `mode_tile` adds
`~D` or `~T`. Blank physical faces are handled by `modeFace`, not here. -/
def guideSpelling (p : TdmParam) (port : GuidePort) : String :=
  modeSpell p.mode (guidePortSpell p.pass p.parity port)

/-! ## Physical label constructors for the pending keyed route and shear -/

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

/-- Override one physical face, matching the source's `with_faces`. -/
def withFace (t : PhysicalTile 3 String) (face : Direction 3)
    (value : Option String) : PhysicalTile 3 String :=
  fun d => if d = face then value else t d

/-- The source's private `shear` glue between one cut endpoint and the seven
inserted vertical bridge cells. The crossed glue itself is part of the
formula, so labels shared by different crossings remain distinguishable. -/
def shearSpelling (crossed : String) (k : Nat) : String :=
  "c43-r1-shear[tdm," ++ crossed ++ "," ++ toString k ++ "]"

/-- One physical vertical shear bridge with its two consecutive private
labels. The pending shear pass determines its position and two directions. -/
def shearBridgeTile (crossed : String) (k : Nat)
    (incoming outgoing : Direction 3) : PhysicalTile 3 String :=
  fun d =>
    if d = incoming then some (shearSpelling crossed k)
    else if d = outgoing then some (shearSpelling crossed (k + 1))
    else none

end Tile.Construction.Family.F0Tdm
