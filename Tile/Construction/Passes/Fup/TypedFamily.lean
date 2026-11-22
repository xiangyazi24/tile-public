/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.Base

@[expose] public section

/-!
# The FUP stock from typed templates (cheap generator; draft, not imported by `Tile`)

`FupCopyFamily` builds FUP as the LIFT_1 String generator with `String.replace` renamings, and
its tiles are closures: every face read re-runs the replacements, and its row order deduplicates
the whole 14k-tile walk by list membership.  Here the same construction is typed:

* **Templates.** A FUP pass is the LIFT_1 station of the identity state at every station of the
  word and the LIFT_1 keyed route, sheared (`Tile.Construction.Passes.Lift.Lift1J.stationL`,
  `Tile.Construction.Passes.Lift.Lift1RouteJ` blocks; the shear of the whole pass is the
  concatenation of these shears, `Tile.Construction.Passes.Lift.Lift1J.shearedPass_source`).  Its
  labels are the pass-`0` typed labels `Tile.Construction.Passes.Fup.TemplateTables.FLab` (`stL`,
  `rtL`); nothing depends on the pass index except the route's last launch.  So the distinct tiles
  of pass `0` are computed once (`templates0`), and pass `j` is `templates0` relabelled by `passLab
  j` (`fupRows`): no list walk over the stock, no per-pass deduplication.  The distinct tiles of the
  two canonical passes (`n = 3`, bits `0,1,0`) are named piece by piece, without comparing tiles:
  station `2` and the third route segment repeat station `0` and the second segment, the second
  segment's west chain repeats the first's, and station `1` adds exactly its tiles carrying a
  bit-dependent label (`bitDep`: a transition-private label, or the reader's `q`/`d`/`sa`); its
  other tiles are station `0`'s.  This is the first-occurrence order of the serial pass (`firstOcc`
  over `passT`, kept as the reference).
* **Labels.** `FupLab`: label `l` of pass `j` (`FUP.(j+1)`), or FAN{side}'s launch.  The route's
  launch of pass `j` *is* pass `j+1`'s LU input at the other parity (`nextLab`), so the handoff
  label has one typed name.
* **Spelling** from typed parts (`bodyL`, `bodyR`, `rawSpell`, `fupSpell`): the LIFT_1 spellings
  (`Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell`, `guidePortSpell`, `resetStartSpell`,
  `Tile.Construction.Passes.Lift.Lft1Route.routeLabel`,
  `Tile.Construction.Passes.Lift.Lft1Shear.shearLabel`) with the state name `FUP.(j+1)`, the key and
  reset token `FUP(j+1)`, the shear tag `fup` and the `FUP{side}`/`FAN{side}` namespace put in
  place, not substituted.  Labels are spelled once each, never per face read.

The row order is the generator's (`gen_round5_fup_lean.py`): pass outer, parity `e, o` inner,
first occurrence along the serial pass (its pieces stationB0, stationB1, first, segEast, segWest,
segWestAtHead, head are that serial order; station 2 repeats station 0).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State step written)
open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell bitSpell storeEdgeSpell GuidePort)
open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab relabel MoveL stationL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR TR LoR WR HR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

/-! ## Typed labels -/

/-- A label of the FUP stock: label `l` of pass `j` (`FUP.(j+1)`), FAN's launch at parity `p`, or
FAN's `ln 0` at parity `p` (`fanLn`, G4-b).  The last two are the labels of FAN's launch tile
(`fanRowT`), the receiver of `FUP.9`'s handoff: `fan p` is its `zm` (what `FUP.9`'s head exposes),
`fanLn p` its `xp`, a label no FUP tile carries (the two FAN-only codes of the literal stock, rows
`7884`/`7885`). -/
inductive FupLab
  | pass (j : Fin 9) (l : FLab)
  | fan (p : Parity)
  | fanLn (p : Parity)
  deriving DecidableEq

/-- The label the route of pass `j` at parity `p` launches: pass `j+1`'s LU input at the other
parity (`fup_stock.launch_of`), FAN's after pass `9`. -/
def nextLab (j : Fin 9) (p : Parity) : FupLab :=
  if h : j.val + 1 < 9 then .pass ⟨j.val + 1, h⟩ (.inl (.rdr p.flip idS (.lo false 3)))
  else .fan p.flip

/-- A pass-`0` typed label in pass `j`. -/
def passLab (j : Fin 9) : FLab → FupLab
  | .inr (p, _, .launch) => nextLab j p
  | l => .pass j l

/-! ## Typed templates -/

/-- The six faces of a typed tile, in `TileRow` order. -/
def faces {α : Type} (t : PhysicalTile 3 α) : List (Option α) :=
    [t xm, t xp, t ym, t yp, t zm, t zp]

/-- A label that depends on the station's bit: transition-private, or the reader's branch-taken
`q`, `d`, `sa`. -/
def bitDep : FLab → Bool
  | .inl (.prv ..) => true
  | .inl (.rdr _ _ (.q _)) => true
  | .inl (.rdr _ _ (.d _)) => true
  | .inl (.rdr _ _ (.sa _)) => true
  | _ => false

/-- A tile with a bit-dependent label. -/
def tileBitDep (t : PhysicalTile 3 FLab) : Bool := (faces t).any fun o => o.any bitDep

/-- Station `b` of parity `p`, typed (positions dropped). -/
def stationTiles (p : Parity) (b : Bool) : List (PhysicalTile 3 FLab) :=
  (stationL p b b).map fun m => relabel (stL p b) m.2

/-- The distinct route tiles of parity `p`: tail, eastmost segment, next segment's lower path,
head. -/
def routeTiles (p : Parity) : List (PhysicalTile 3 FLab) :=
  (TR ++ LoR true ++ WR ++ LoR false ++ HR).map fun m => relabel (rtL p) m.2

/-- **The pass-`0` templates of parity `p`**, in the serial pass's first-occurrence order. -/
def templatesP (p : Parity) : List (List (Option FLab)) :=
  ((stationTiles p false ++ (stationTiles p true).filter tileBitDep) ++ routeTiles p).map faces

/-- **The pass-`0` templates**: parity `e`, then `o` (no tile compared with another). -/
def templates0 : List (List (Option FLab)) := templatesP .even ++ templatesP .odd

/-- **The FUP rows**: pass `j`'s rows are the templates in pass `j`. -/
def fupRows : List (List (Option FupLab)) :=
  (List.finRange 9).flatMap fun j => templates0.map fun r => r.map (Option.map (passLab j))

/-- **FAN's launch tile at parity `p`** (G4-b; the literal rows `7884`/`7885`,
`fanLaunchE`/`fanLaunchO`, `⟨0, 4537, 0, 0, 4575, 0⟩` and `⟨0, 4556, 0, 0, 4612, 0⟩`): FAN's launch
`fan p` on `zm`, FAN's `ln 0` (`fanLn p`) on `xp`, in `TileRow` face order. -/
def fanRowT (p : Parity) : List (Option FupLab) :=
    [none, some (.fanLn p), none, none, some (.fan p), none]

/-! ## Spelling from typed parts -/

def stTok (p : Parity) (st : String) : String := paritySpell p ++ ":k" ++ st

def tup (p : Parity) (st : String) (b : Bool) : String :=
  paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b ++ "," ++ bitSpell (written idS b) ++
      "," ++
    stTok p st

def nb (raw : String) : String := "north[north17[base," ++ raw ++ "]]"

/-- The text after the `c43-r1-` root of a non-shear station label
(`Tile.Construction.Passes.Lift.Lft1Spelling`), state name `st`, reset token `key`. -/
def bodyL (st key : String) (p : Parity) (b : Bool) : LL → String
  | .lo _ n => nb ("lo[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ toString n ++ "]")
  | .ln e => nb ("ln[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ toString e.val ++ "]")
  | .bi => nb ("bi[" ++ paritySpell p ++ "," ++ stTok p st ++ "]")
  | .cp => nb ("cp[" ++ paritySpell p ++ "," ++ stTok p st ++ "]")
  | .branch b' => nb ("branch[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .q b' => nb ("q[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .d b' => nb ("d[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .sa b' => nb ("sa[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .store e => nb ("store[" ++ tup p st b ++ "," ++ storeEdgeSpell e ++ "]")
  | .northPath n => nb ("np[" ++ tup p st b ++ "," ++ toString n ++ "]")
  | .evenJog e => nb ("even-jog[" ++ tup p st b ++ "," ++ toString e.val ++ "]")
  | .evenDrop e => nb ("even-drop[" ++ tup p st b ++ "," ++ toString e.val ++ "]")
  | .oddRepair n => nb ("odd-repair[" ++ tup p st b ++ "," ++ toString n ++ "]")
  | .returnPath n => nb ("return[" ++ tup p st b ++ "," ++ toString n ++ "]")
  | .bridge k o => "north[north17[bridge," ++ tup p st b ++ "," ++ toString k.val ++ "," ++
      (if o then "out" else "in") ++ "]]"
  | .guide .entrance => "guide-in[" ++ paritySpell p ++ "," ++ st ++ "]"
  | .guide (.edge i) => "edge[guide," ++ paritySpell p ++ "," ++ st ++ "," ++ toString i.val ++ "]"
  | .guide .fork => "guide-fork[" ++ paritySpell p ++ "," ++ st ++ "]"
  | .reset => "reset-start[" ++ paritySpell p ++ "," ++ key ++ "]"
  | .shear _ _ => ""
  | .missing => ""

/-- `Tile.Construction.Passes.Lift.Lft1Route.routeLabel` after the root, key `key`. -/
def rl (key fam : String) (fields : List String) : String :=
  fam ++ "[" ++ String.intercalate "," fields ++ "]#" ++ key

def fm (first : Bool) : String := if first then "first" else "middle"

/-- The text after the root of a non-shear route label (`Tile.Construction.Passes.Lift.Lft1Route`),
key `key`. -/
def bodyR (key : String) (p : Parity) : LR → String
  | .resetStart => "reset-start[" ++ paritySpell p ++ "," ++ key ++ "]"
  | .tailEdge i => rl key "edge" ["tail", paritySpell p, toString i]
  | .tailFork => rl key "reset-tail-fork" [paritySpell p]
  | .lowerStart f => rl key "reset-lower" [paritySpell p, fm f]
  | .lowerEdge f i => rl key "edge" ["lower", paritySpell p, fm f, toString i]
  | .westIn => rl key "reset-west-in" [paritySpell p]
  | .westEdge i => rl key "edge" ["west", paritySpell p, toString i]
  | .westArrive => rl key "reset-arrive" [paritySpell p]
  | .upperStart => rl key "reset-upper" [paritySpell p]
  | .headEdge i => rl key "edge" ["head", paritySpell p, toString i]
  | .launch => ""
  | .shear _ _ => ""
  | .missing => ""

def stName (j : Fin 9) : String := "FUP." ++ toString (j.val + 1)
def keyName (j : Fin 9) : String := "FUP" ++ toString (j.val + 1)

/-- FAN{side}'s launch at parity `p`, after the root (`fup_stock.fan_launch`). -/
def fanBody (side : Fin 4) (p : Parity) : String :=
  nb ("lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kFAN" ++ toString side.val ++ ".14,3]")

/-- FAN's `ln 0` at parity `p`, after the root.  The pinned source tail (`FupSpellingData`, names
`4536` and `4555`) spells the FAN state `kFAN0.14` for every side; only the outer namespace is the
side's (`Tile.Construction.Passes.Fup.String.labelName side i = fupPrefix side ++ tailName i`). -/
def fanLnBody (p : Parity) : String :=
  nb ("ln[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kFAN0.14,0]")

end Tile.Construction.Passes.Fup.TypedFamily
