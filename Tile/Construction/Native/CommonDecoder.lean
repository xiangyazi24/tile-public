/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Race.Spelling
public import Tile.Construction.Frames.Frozen

@[expose] public section


/-!
# Common String decoder for the R5 platform

These classifiers interpret source RACE and SELECT constructors after their
installed physical rendering. They depend on neither a target code nor a
fixed macroblock size.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.CommonDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! ## Independent source grammar for the common claim labels -/

namespace RaceClaimSource

/-- The two live port roles of the source WIN_CLAIM constructor. -/
inductive Port where
  | incoming
  | launch
  deriving DecidableEq

def stem : Port → String
  | .incoming => "c43-r1-R5-centre-port[]"
  | .launch => "c43-r1-win-climb[in]"

def sideTag (side : Fin 4) : String := "#side" ++ toString side.val

def spell (side : Fin 4) (port : Port) : String :=
  stem port ++ sideTag side

end RaceClaimSource

namespace RaceClaimSyntax

/-- Membership in the source grammar for one side: either claim-port stem,
followed by its side tag and one optional installed-frame suffix. -/
def labelHasSide (side : Fin 4) (s : String) : Bool :=
  ["", "@F1", "@F2", "@F3"].any fun suffix =>
    s == RaceClaimSource.spell side .incoming ++ suffix ||
    s == RaceClaimSource.spell side .launch ++ suffix

/-- Parse the semantic side from the source claim grammar, including optional
outer frame suffixes. No inventory or native label dictionary is consulted. -/
def sideOfLabel (s : String) : Option (Fin 4) :=
  if labelHasSide 0 s then some 0
  else if labelHasSide 1 s then some 1
  else if labelHasSide 2 s then some 2
  else if labelHasSide 3 s then some 3
  else none

/-- A claim label of source side `side` carrying the suffix of installed frame `frame`. -/
def labelAt (side frame : Fin 4) (s : String) : Bool :=
  s == RaceClaimSource.spell side .incoming ++ Tile.Construction.Frames.Frozen.suffix frame ||
    s == RaceClaimSource.spell side .launch ++ Tile.Construction.Frames.Frozen.suffix frame

/-- The installed frame of a claim label of source side `side`. -/
def frameOfLabel (side : Fin 4) (s : String) : Option (Fin 4) :=
  if labelAt side 0 s then some 0
  else if labelAt side 1 s then some 1
  else if labelAt side 2 s then some 2
  else if labelAt side 3 s then some 3
  else none

/-- **The physical gate of a claim label**: the source side turned by the installed frame,
`frame + side`. The framed claim `Tile.Construction.Frames.Frozen.tile frame (claimTile side)` is
the source claim turned first by `side` and then by `frame`, so its incoming face points along gate
`frame + side`; the SELECT stations it gates are `D.station (frame + side)` (station frame `rotQn
d`). -/
def gateOfLabel (s : String) : Option (Fin 4) :=
  (sideOfLabel s).bind fun side => (frameOfLabel side s).map (· + side)

end RaceClaimSyntax

/-- **The side a centre tile gates**: the physical gate `frame + side` read from the claim launch
face (the source side tag and the installed frame suffix). Reading only the source side tag
(`sideOfLabel`) is off by the frame: at frame `2` the winner on receiving side `s` writes the
stations of side `opp s` (`R5SideMismatch`). -/
def sideOf (τ : PhysicalTile 3 String) : Option (Fin 4) :=
  (τ Tile.Construction.Race.Generated.zp).bind RaceClaimSyntax.gateOfLabel

#print axioms RaceClaimSyntax.sideOfLabel
#print axioms RaceClaimSyntax.gateOfLabel
#print axioms sideOf

end Tile.Construction.Native.CommonDecoder
