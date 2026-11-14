/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TdmStructuralCore
public import Tile.Section4.U4.Frames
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

namespace Tile.Section4.U4.FamilyF0TdmStructural

open Tile.Section4.U4.TdmStructuralCore

/-- One iteration of the exact TDM source loops. The `Fin` seed ranks the
`itertools.product((0,1), repeat=min(n,2))` bit vectors in Python order. -/
structure TdmParam where
  pass : Pass
  mode : Mode
  parity : Parity
  n0 : Fin 5
  seed : Fin (2 ^ Nat.min (n0.val + 1) 2)
  deriving Fintype

/-- Bit `i` of the source seed, with the most significant bit first as in
Python's product order. Only the first two seed positions can be used. -/
def seedBit (p : TdmParam) (i : Nat) : Bool :=
  Nat.testBit p.seed.val (Nat.min (p.n0.val + 1) 2 - 1 - i)

/-- The source word `bb`: true, followed by available seed bits, followed by
false padding, truncated to `n`. For `n=1` both seeds produce `[true]`; for
`n=2` the second seed bit is discarded. -/
def sourceWord (p : TdmParam) : List Bool :=
  List.ofFn (fun i : Fin (p.n0.val + 1) =>
    if i.val = 0 then true
    else if i.val ≤ 2 then seedBit p (i.val - 1)
    else false)

theorem sourceWord_length (p : TdmParam) :
    (sourceWord p).length = p.n0.val + 1 := by
  simp [sourceWord]

/-- The first station always reads the leading source bit, independently of
the enumerated seed. -/
theorem sourceWord_head (p : TdmParam) :
    (sourceWord p).head? = some true := by
  simp [sourceWord, List.ofFn_succ]

/-- The one-state-per-pass source driver copies every bit and retains its
pass state. This is the semantic station trace before tile construction. -/
def copyTrace (p : TdmParam) : List (Bool × Pass) :=
  (sourceWord p).map (copyDelta p.pass)

theorem copyTrace_bits (p : TdmParam) :
    (copyTrace p).map Prod.fst = sourceWord p := by
  simp [copyTrace, List.map_map, Function.comp_def, copyDelta]

theorem copyTrace_states (p : TdmParam) :
    (copyTrace p).map Prod.snd =
      (sourceWord p).map (fun _ => p.pass) := by
  simp [copyTrace, List.map_map, Function.comp_def, copyDelta]

/-- Exact String spelling of a TDM guide connector after `mode_tile` adds
`~D` or `~T`. Blank physical faces are handled by `modeFace`, not here. -/
def guideSpelling (p : TdmParam) (port : GuidePort) : String :=
  modeSpell p.mode (guidePortSpell p.pass p.parity port)

/-- Exact order of the private route suffix and mode suffix. The reset-start
face and receiver launch are explicit overrides in the pending route port. -/
def routeSpelling (p : TdmParam) (base : String) : String :=
  routePrivateSpell p.pass p.mode base

/-- The typed launch emitted by the pass's final route tile. For passes one
and two it enters the next TDM pass at opposite parity; pass three enters
DELAY in the same mode. Its source String rendering belongs to the physical
route port, where the final `zp` is restored after mode suffixing. -/
def nextLaunch (p : TdmParam) : Label :=
  gateLaunch p.pass p.mode p.parity

/-! ## Physical label constructors for the pending keyed route and shear -/

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

/-- Override one physical face, matching the source's `with_faces`. -/
def withFace (t : PhysicalTile 3 String) (face : Direction 3)
    (value : Option String) : PhysicalTile 3 String :=
  fun d => if d = face then value else t d

/-- The route key selected by the one-state-per-pass TDM copy driver. -/
def passKey (p : TdmParam) : String :=
  "TDM" ++ toString (p.pass.val + 1)

/-- The keyed route's first `ym` override, before mode suffixing. -/
def resetStartSpelling (p : TdmParam) : String :=
  "c43-r1-reset-start[" ++ parityName p.parity ++ "," ++ passKey p ++ "]"

/-- Exact face transformation performed by `keyed_route` followed by the TDM
branch of `lift_pass`: key every present base face, override the first route
tile's `ym`, mode-suffix the route, then restore the last tile's `zp` to the
receiver launch. The input is one base return-route tile; its geometry and
the receiver launch String are supplied by separate source constructors. -/
def keyedRouteTile (p : TdmParam) (first last : Bool)
    (launch : String) (base : PhysicalTile 3 String) :
    PhysicalTile 3 String :=
  let keyed := GlueLift.liftTile (fun g => g ++ "#" ++ passKey p) base
  let started := if first then withFace keyed ym (some (resetStartSpelling p)) else keyed
  let routed := if last then withFace started zp (some launch) else started
  let moded := GlueLift.liftTile (modeSpell p.mode) routed
  if last then withFace moded zp (some launch) else moded

/-- The TDM gate exposes the receiver's launch without a second mode suffix. -/
theorem keyedRouteTile_last_zp (p : TdmParam) (first : Bool)
    (launch : String) (base : PhysicalTile 3 String) :
    keyedRouteTile p first true launch base zp = some launch := by
  simp [keyedRouteTile, withFace]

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

theorem shearBridgeTile_incoming (crossed : String) (k : Nat)
    (incoming outgoing : Direction 3) :
    shearBridgeTile crossed k incoming outgoing incoming =
      some (shearSpelling crossed k) := by
  simp [shearBridgeTile]

theorem shearBridgeTile_outgoing (crossed : String) (k : Nat)
    (incoming outgoing : Direction 3) (hne : incoming ≠ outgoing) :
    shearBridgeTile crossed k incoming outgoing outgoing =
      some (shearSpelling crossed (k + 1)) := by
  simp [shearBridgeTile, hne.symm]

#print axioms sourceWord_length
#print axioms sourceWord_head
#print axioms copyTrace_bits
#print axioms copyTrace_states
#print axioms keyedRouteTile_last_zp
#print axioms shearBridgeTile_incoming
#print axioms shearBridgeTile_outgoing

end Tile.Section4.U4.FamilyF0TdmStructural
