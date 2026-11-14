/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.PackedRoute
public import Tile.Section4.Round3.TravelV2Gen.TemplateGeometry

@[expose] public section


/-!
# Round-3 TRAVEL v2: the per-template check

The generated data (`TravelV2Gen.Data`) holds the packed F_0 stock and the TRAVEL v2
driver tables.  This module defines the Boolean check `tplOK t` of one station
template `t = (p * NS + s) * 2 + b` (parity `p`, driver state `s`, read bit `b`);
`TravelV2Gen.Checks.tpl_all` decides it for all `2 * 2 * NS` templates, and
`PassDriverTravel` turns it into the `Obligations` of the generic R1 pass.

Station-local cells, as position keys `(x + 1) * 4096 + (y + 1) * 64 + z`
(`PackedRoute.keyPos`):

* `kLU = (-1, 1, 1)`: the LU, first cell of every template;
* `kParent = (-1, 1, 0)`: the previous station's decision fork (parent blocker);
* `kRead b`: the read guard, `(2, 0, 0)` for `b = 1` and `(2, 2, 0)` for `b = 0`;
* `kFork = (31, 1, 0)`: the decision fork, last cell of every template;
* `kNext = (31, 1, 1)`: the nonfinal exit (next LU), guard of a final station;
* `kFinal = (31, 2, 0)`: the final exit (head of the keyed route), guard of a nonfinal
  station.

`tplOK t` checks: the template route against the whole stock with the parent and the
read guard occupied (`routeCheck`); its first cell is the LU of state `s` and its last
cell is the fork; every cell lies in the slab `-1 ≤ x ≤ 31` with the face conditions
of the separation argument and avoids both exit cells; the fork-to-exit step to the
next LU with the final-exit cell occupied; and, when the state reached has a live key,
the fork-to-exit step to the head of that key's route with the next-LU cell occupied.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.TravelV2Gen

open Tile.Checker.PackedTable Tile.Checker.PackedStock Tile.Checker.PackedRoute

/-- `(-1, 1, 1)`: the LU. -/
def kLU : ℕ := 129
/-- `(-1, 1, 0)`: the parent blocker. -/
def kParent : ℕ := 128
/-- `(31, 1, 0)`: the decision fork. -/
def kFork : ℕ := 131200
/-- `(31, 1, 1)`: the nonfinal exit. -/
def kNext : ℕ := 131201
/-- `(31, 2, 0)`: the final exit. -/
def kFinal : ℕ := 131264
/-- The read guard of bit `b` (`1`: `(2, 0, 0)`, `0`: `(2, 2, 0)`). -/
def kRead (b : ℕ) : ℕ := cond (Nat.beq b 1) 12352 12480

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- The original packed entries of template `t`, retained for the equality bridge. -/
noncomputable def legacyTplEnts (t : ℕ) : List (ℕ × ℕ) :=
  (List.range' (tplOffTab.get t) (Nat.sub (tplOffTab.get (Nat.add t 1)) (tplOffTab.get t))).map
    tplEntry

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- Templates use bounded coordinate skeletons and the original installed row payloads.
Indices outside the installed template range retain the legacy lookup verbatim. -/
noncomputable def tplEnts (t : ℕ) : List (ℕ × ℕ) :=
  if t < 2064 then
    skeletonEntries (templateSkeleton t) ((legacyTplEnts t).map Prod.snd)
  else legacyTplEnts t

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- Installed template entries inherit their box from bounded coordinates. -/
theorem tplEnts_bounds (t : ℕ) (ht : t < 2064) (e : ℕ × ℕ)
    (he : e ∈ tplEnts t) :
    -1 ≤ keyPos e.1 0 ∧ keyPos e.1 0 ≤ 31 ∧
    -1 ≤ keyPos e.1 1 ∧ keyPos e.1 1 ≤ 20 ∧
    0 ≤ keyPos e.1 2 ∧ keyPos e.1 2 ≤ 7 := by
  rw [tplEnts, if_pos ht] at he
  exact skeletonEntries_bounds _ _ e he

/-- The occupied mask of a template check: parent and read guard. -/
def baseMask (b : ℕ) : ℕ := setOcc (setOcc 0 kParent) (kRead b)

/-- Per-cell geometry: in the slab `x ≤ 31` (keys have `x ≥ -1`); on the `x = -1` face
only cells with `z ≤ 2` other than the parent; on the `x = 31` face only the fork or
cells with `z ≥ 6`; never an exit cell. -/
def keyOK (k : ℕ) : Bool :=
  Nat.ble (Nat.div k 4096) 32 &&
    (!(Nat.beq (Nat.div k 4096) 0) || (Nat.ble (Nat.mod k 64) 2 && !(Nat.beq k kParent))) &&
    (!(Nat.beq (Nat.div k 4096) 32) || Nat.beq k kFork || Nat.ble 6 (Nat.mod k 64)) &&
    !(Nat.beq k kNext) && !(Nat.beq k kFinal)

/-- The head of a template is the LU cell with the given row. -/
def headOK (ents : List (ℕ × ℕ)) (lu : ℕ) : Bool :=
  match ents with
  | [] => false
  | e :: _ => Nat.beq e.1 kLU && Nat.beq e.2 lu

/-- The state after state `s` reads bit `b`. -/
noncomputable def stepN (s b : ℕ) : ℕ := stepTab.get (Nat.add (Nat.mul 2 s) b)

/-- The LU row of state `s` at parity `p`. -/
noncomputable def luRow (p s : ℕ) : ℕ := luTab.get (Nat.add (Nat.mul p NS) s)

/-- The head row of the route of live key `k` at parity `p`. -/
noncomputable def resetRow (p k : ℕ) : ℕ := resetTab.get (Nat.add (Nat.mul p 8) k)

/-- The mask after placing the cells of `pre`. -/
def foldMask (m : ℕ) (pre : List (ℕ × ℕ)) : ℕ := pre.foldl (fun m e => setOcc m e.1) m

/-- **The check of template `t`.** -/
noncomputable def tplOK (t : ℕ) : Bool :=
  let p := Nat.div t (Nat.mul 2 NS)
  let s := Nat.mod (Nat.div t 2) NS
  let b := Nat.mod t 2
  let ents := tplEnts t
  let m0 := baseMask b
  let s' := stepN s b
  let pre := ents.dropLast
  let fork := ents.getLastD (0, 0)
  Nat.blt 1 ents.length && routeCheck stock m0 ents && headOK ents (luRow p s) &&
    Nat.beq fork.1 kFork && ents.all (fun e => keyOK e.1) &&
    stepCheck stock (foldMask (setOcc m0 kFinal) pre) fork (kNext, luRow p s') &&
    (Nat.beq (keyTab.get s') 0 ||
      stepCheck stock (foldMask (setOcc m0 kNext) pre) fork (kFinal, resetRow p (keyTab.get s')))

/-- The driver tables are well-formed: every transition lands in a state, every key is
`≤ 7`. -/
noncomputable def driverOK (i : ℕ) : Bool :=
  Nat.blt (stepTab.get i) NS && Nat.ble (keyTab.get (Nat.div i 2)) 7

end Tile.Section4.Round3.TravelV2Gen
