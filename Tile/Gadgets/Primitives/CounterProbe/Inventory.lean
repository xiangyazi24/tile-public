/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Frame
public import Tile.ATAM.TileType
public import Mathlib.Tactic.DeriveFintype

@[expose] public section


/-!
# The fixed finite inventory of the counter probe

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 and
its delegated references give no complete tile table for the binary counter:
they describe the mechanism in prose and figures. Everything in this module is
therefore a reconstruction that has to stand on its own proofs. No paper erratum
is claimed.

This module freezes the construction's finite physical alphabet: a `Glue` type,
a `Role` type, a strength-one glue physics, the total six-face tile represented
by each role, and the resulting `tileSet`. It is **not** a `System`, contains no
seed assembly, no reachability and no semantic run theorem.

## The three doors of a hub, and what a hub may know

The reader/writer column of `Geometry.lean` begins at a **hub**, the arm cell of
a logical bit. The accepted coordinates give that hub exactly three control
neighbours: the two micro-`z` cells `(x, y, ±1)` and the outward cell
`(x, y + 1, 0)`. This module wires all three as **positive outputs** of the hub
tile:

* `up` and `dn` carry `bodySeam 0 false borrow` and `bodySeam 0 true borrow`;
* `outw` carries `eowDoor borrow`.

Occupancy — not a matching blocker glue — is what selects among them. At an
ordinary bit the previous row's bump fills one micro-`z` cell and its guard
fills the outward cell, so exactly one micro door is vacant and its label names
the digit that was *observed*. At end of word both micro cells are filled and
the outward cell is vacant, so the end-of-word head is the unique continuation.
Every blocker's face toward the hub is blank, which is why a blocked door is
removed by occupancy rather than by a failed match.

Consequently a hub tile may depend on the **incoming borrow only**: the digit it
is about to read is not yet knowable at its own placement. That is enforced by
the type of the wiring table — `faceList (.bodyPhase 0 b borrow)` does not
mention `b` — and recorded as `bodyPhase_hub_tile_bit_independent`.

## Why roles are phase-indexed, and state-indexed

The accepted geometry forces the phase index. Consecutive body step `4 → 5` is
`(2,0,0) → (2,-1,0)`, an inward step, so a plain path cell must expose the
intra-column seam glue on its inward face and its successor the same glue
outward. But `Classifier.SameColumnLedger` audits the *nonconsecutive* pair
`(3, 16)`, whose offsets `(1,0,0)` and `(1,-1,0)` differ by exactly `(0,-1,0)` —
the same inward/outward face pair. A family-level alphabet would give them one
common role, and at temperature one `bond` is exact label equality, so phase `3`
and phase `16` would bond at an audited nonconsecutive contact. Blanking that
face is not available either: it would erase the consecutive `4 → 5` seam.

The **state** index is forced by a second, dynamic requirement: a column that
observed digit `b` under incoming borrow `borrow` must not be able to continue,
midway, as the column of a different history. Every intra-column seam therefore
carries `(b, borrow)` as well as its phase, so a phase seam only ever bonds to
the same history. The two digits a column computes are *not* free parameters:
the written digit and the outgoing borrow are `Binary.subtractBit b borrow`,
definitionally, through `outBit` and `outBorrow`.

A phase index is a constant of the construction: it does not mention `width`,
`initial`, a row, a bit position or a coordinate. Neither does a `Bool`.

## Status

Author-side increment. The zero-result branch — what an end-of-word head does
when the outgoing borrow survived, i.e. when the row was already zero — has no
drawn geometry yet; `zeroEnter` and `tipEnter` are present in the alphabet with
no drawn face, and that is recorded by `usedGlue` rather than silently omitted.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Inventory

open Tile.ATAM

/-! ## 1. The glue alphabet

Every label below is a *seam name*, not a value: the physics gives each of them
strength one and bonds exactly equal labels. Seams of the accepted geometry are
indexed by the serialization step they join **and by the history they carry**,
which is what keeps nonconsecutive contacts blank and forbids a mid-column
change of history. -/

/-- **The finite glue alphabet.** No constructor carries `Nat`, a width, an
initial value, a row, a bit position, a coordinate or layout data; the only
parameters are fixed `Fin n` phase indices and `Bool` digits. -/
inductive Glue where
  /-- Seam joining body phase `k` to body phase `k + 1` inside one column that
  observed digit `b` under incoming borrow `borrow`. Index `0` is the pair of
  **reader doors** of a hub: the hub exposes it on both micro-`z` faces, once
  for each digit, and the branch cell that actually attaches exposes the copy
  naming the digit whose door was vacant. -/
  | bodySeam (k : Fin 25) (b borrow : Bool)
  /-- The **outward end-of-word door** of a hub, carrying the borrow that hub
  received. It is positive at every hub; at an ordinary bit the cell it points
  at is filled by the previous row's guard. -/
  | eowDoor (borrow : Bool)
  /-- The **borrow chain**: exposed east by a column exit, west by the hub of
  the next column, east by the arrival block that launches a new row, and east
  by the seed's start tile that launches the whole probe. -/
  | borrow (live : Bool)
  /-- Seam joining head phase `k` to head phase `k + 1`, where head phase `k` is
  end-of-word route index `k + 2`. Route index `0` is the last ordinary column's
  own exit and route index `1` is the end-of-word hub, so neither is a head
  cell. The head carries the row's surviving borrow. -/
  | headSeam (k : Fin 35) (borrow : Bool)
  /-- Repeated seam of the westward return rail. -/
  | railStep
  /-- Seam joining the western end of the return rail to the arrival descent. -/
  | railExit
  /-- Seam joining arrival phase `m` to arrival phase `m + 1`. There are five
  such steps, not six: route arrival index `6` is the next row's own hub. -/
  | arrivalSeam (m : Fin 5)
  /-- Seam joining a row marker to its own connector. -/
  | markerStep
  /-- Seam joining a connector to the next row's marker. -/
  | connectorStep
  /-- Seam by which the final connector enters the zero-result branch. -/
  | zeroEnter
  /-- Repeated seam of the pre-center stem. -/
  | stemStep
  /-- Seam joining the last stem cell to the pre-center tip. -/
  | tipEnter
  /-- The centre claim's only positive input, exposed by the tip. -/
  | claimEnter
  /-- Seam joining the seed's start tile to the western cap of its backbone. -/
  | seedStem
  /-- Repeated seam of the seed's horizontal backbone. It is **capped** at both
  ends by roles that do not carry it outward, so no further backbone cell can
  ever be appended. -/
  | seedLane
  /-- Seam joining a backbone guard to the connector that carries its digit
  bump, on the micro-`z` side that digit names. -/
  | seedRise (b : Bool)
  /-- Seam joining a bit connector to the bit bump one plane inward of it. -/
  | seedBumpSeam (b : Bool)
  /-- Seam joining the eastern cap of the backbone to one of the two sentinel
  turns. -/
  | seedTurnSeam (s : Bool)
  /-- Seam joining a sentinel turn to its elbow, which is the cell that carries
  the sentinel past the vacant end-of-word door. -/
  | seedElbowSeam (s : Bool)
  /-- Seam joining a sentinel elbow to the sentinel blocker it drops onto one
  of the two micro-`z` doors of the sentinel hub. -/
  | seedDropSeam (s : Bool)
  deriving DecidableEq, Fintype

/-! ## 2. The role alphabet -/

/-- **The finite role alphabet.** One constructor family per physical family of
the construction. Accepted-geometry families carry their serialization phase as
a fixed `Fin n`; a column body additionally carries the digit it observed and
the borrow it received, since those are what its seams transport. -/
inductive Role where
  /-- Phase `k` of the twenty-six-cell body of a column that observed digit `b`
  under incoming borrow `borrow`. Phase `0` is the hub, whose six faces do
  **not** mention `b`: the digit is not knowable when the hub is placed. -/
  | bodyPhase (k : Fin 26) (b borrow : Bool)
  /-- Head phase `k`, which is **end-of-word route index `k + 2`**. Indices `0`
  and `1` are omitted deliberately: `EowRoute.head?_eowRoute` proves index `0`
  is phase `25` of the last ordinary column, and index `1` is the end-of-word
  hub, which is an ordinary `bodyPhase 0` tile. Giving either a head role would
  tile one cell twice, and would let the head bypass the hub's door test. -/
  | headPhase (k : Fin 36) (borrow : Bool)
  /-- A cell of the repeated westward return rail. -/
  | railTile
  /-- The **west terminus** of the return rail: the one rail cell that also
  faces the arrival descent below it. A uniform rail tile cannot carry that
  face, because every rail cell would then admit a descent. -/
  | railEndTile
  /-- Phase `m` of the arrival descent, `m < 6`. Arrival index `6` is omitted
  deliberately: `EowRoute.getLast?_eowRoute` proves it is `armCell 0 (r + 1)`,
  the next row's own hub, so giving it an arrival role would tile one cell
  twice. -/
  | arrivalPhase (m : Fin 6)
  /-- The marker cell of the zero-result suffix. -/
  | markerTile
  /-- The connector cell of the zero-result suffix. -/
  | connectorTile
  /-- A cell of the repeated pre-center stem. -/
  | stemTile
  /-- The pre-center tip. -/
  | tipTile
  /-- The centre claim. -/
  | claimTile
  /-- **The seed's start tile**, the unique cell of the seed that exposes a
  positive face into vacuum. That face is the fixed initial borrow, and it
  points at the hub of logical bit zero. -/
  | seedStart
  /-- **The western cap of the seed backbone**: it joins the start tile below it
  to the backbone east of it, and carries no westward lane face, so the
  backbone cannot be extended west. -/
  | seedCapWest
  /-- An ordinary interior cell of the seed backbone. -/
  | seedFill
  /-- **The eastern cap of the seed backbone**: it carries no eastward lane
  face, so the backbone cannot be extended east; instead it turns into the two
  sentinel arms. -/
  | seedCapEast
  /-- A **backbone guard** of the seed: the backbone cell directly outward of
  the hub of one logical bit. Its face toward that hub is blank, so it blocks
  the end-of-word door by occupancy alone. It carries the digit only because
  its connector hangs on the micro-`z` side that digit names. -/
  | seedGuard (b : Bool)
  /-- A **bit connector** of the seed: the cell that carries a digit off the
  backbone onto the micro-`z` side naming it. -/
  | seedConnector (b : Bool)
  /-- A **bit bump** of the seed: the cell occupying one micro-`z` reader door
  of a hub. Its face toward that hub is blank. -/
  | seedBump (b : Bool)
  /-- A **sentinel turn**: the cell that leaves the eastern cap of the backbone
  on one micro-`z` side. -/
  | seedTurn (s : Bool)
  /-- A **sentinel elbow**: the cell that carries a sentinel arm east past the
  end-of-word door of the sentinel hub, which stays vacant. -/
  | seedElbow (s : Bool)
  /-- A **sentinel blocker**: the cell occupying one micro-`z` reader door of
  the sentinel hub. Its face toward that hub is blank, and both doors are
  blocked, which is what leaves the end-of-word door as the unique
  continuation. -/
  | seedBlocker (s : Bool)
  deriving DecidableEq, Fintype

/-! ## 3. Strength-one glue physics -/

/-- **The glue physics.** Every named glue has strength one: the construction is
a temperature-one system, so a single matching face suffices to attach and no
label is ever stronger than another. -/
def physics : GluePhysics Glue where
  strength := fun _ => 1

/-- Every glue has strength one. -/
@[simp] theorem strength_eq_one (g : Glue) : physics.strength g = 1 := rfl

/-- **Bond positivity is exact label equality on mate faces.** This is the
temperature-one interaction law specialised to this alphabet: two abutting faces
interact exactly when both are non-blank and carry the same label. -/
theorem bond_pos_iff (a b : GluePort Glue) :
    0 < physics.bond a b ↔ ∃ g, a = some g ∧ b = some g := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨g, ha, hb, -⟩; exact ⟨g, ha, hb⟩
  · rintro ⟨g, ha, hb⟩; exact ⟨g, ha, hb, by simp⟩

/-! ## 4. Directions of the frame, named -/

/-- The east face, `+x`. -/
def east : Tile.Geometry.Direction 3 := ⟨0, .positive⟩
/-- The west face, `-x`. -/
def west : Tile.Geometry.Direction 3 := ⟨0, .negative⟩
/-- The inward face, `-y`, toward the supertile centre. -/
def inw : Tile.Geometry.Direction 3 := ⟨1, .negative⟩
/-- The outward face, `+y`. -/
def outw : Tile.Geometry.Direction 3 := ⟨1, .positive⟩
/-- The upward micro face, `+z`. -/
def up : Tile.Geometry.Direction 3 := ⟨2, .positive⟩
/-- The downward micro face, `-z`. -/
def dn : Tile.Geometry.Direction 3 := ⟨2, .negative⟩

/-- The micro face **away from** the bump a digit names: a written one sits
above the arm that reads it, so the free branch a hub probes for a one is below
it. This is the direction of the reader door that stays vacant. -/
def micro (b : Bool) : Tile.Geometry.Direction 3 := if b then dn else up

/-- The micro face **toward** the bump a digit names, i.e. the door a written
`b` blocks. It is the opposite of `micro b`, and this is proved rather than
assumed. -/
def bumpSide (b : Bool) : Tile.Geometry.Direction 3 := if b then up else dn

/-- The blocked door is the opposite of the free door. -/
theorem bumpSide_eq (b : Bool) : bumpSide b = (micro b).opposite := by
  cases b <;> decide

/-! ## 5. The arithmetic a column commits, and the step tables

One entry per consecutive serialization step of each accepted family. These are
the *only* place a face direction is chosen, and every port assignment below
reads them. -/

/-- **The digit a column writes**, obtained definitionally from the arithmetic
kernel's single-digit borrow step. A column never carries its output digit as a
free parameter. -/
def outBit (b borrow : Bool) : Bool := (Binary.subtractBit b borrow).1

/-- **The borrow a column hands to the next column**, obtained definitionally
from the arithmetic kernel's single-digit borrow step. -/
def outBorrow (b borrow : Bool) : Bool := (Binary.subtractBit b borrow).2

/-- The observed digit and the incoming borrow determine the written digit, and
conversely the observed digit and the written digit determine the incoming
borrow: the history parameters and the geometry parameters are interchangeable
descriptions of one column. -/
theorem outBit_involutive (b borrow : Bool) : outBit b (outBit b borrow) = borrow := by
  cases b <;> cases borrow <;> rfl

/-- **The oriented step from body phase `k` to body phase `k + 1`**, read off
the accepted `Incidence.columnOffsets`. Only the four micro steps depend on a
digit: `bI` is the digit the column reads and `bO` the digit it writes. -/
def bodyStep (bI bO : Bool) (k : Fin 25) : Tile.Geometry.Direction 3 :=
  match (k : ℕ) with
  | 0 => micro bI
  | 1 => east
  | 2 => (micro bI).opposite
  | 3 => east
  | 4 => inw
  | 5 => micro (!bO)
  | 6 => micro (!bO)
  | 7 => micro (!bO)
  | 8 => inw
  | 9 => west
  | 10 => west
  | 11 => micro bO
  | 12 => micro bO
  | 13 => outw
  | 14 => micro bO
  | 15 => east
  | 16 => micro (!bO)
  | 17 => inw
  | 18 => micro (!bO)
  | 19 => east
  | 20 => east
  | 21 => outw
  | 22 => micro bO
  | 23 => micro bO
  | _ => outw

/-- **The step table of a column with a given history.** The column that
observed `b` under borrow `borrow` writes `outBit b borrow`, so its geometric
step table is the accepted `bodyStep` at those two digits. This composition is
the only bridge between the history parameters of a role and the accepted
coordinates. -/
def phaseStep (b borrow : Bool) (k : Fin 25) : Tile.Geometry.Direction 3 :=
  bodyStep b (outBit b borrow) k

/-- **The oriented step from head phase `k` to head phase `k + 1`**, i.e. from
end-of-word route index `k + 1` to route index `k + 2`, read off the accepted
`EowRoute.eowHeadOffsets`. No head step depends on a digit. Index `0` is the
step out of the end-of-word hub through its outward door. -/
def headStep (k : Fin 36) : Tile.Geometry.Direction 3 :=
  match (k : ℕ) with
  | 0 => outw
  | 1 => east
  | 2 => inw
  | 3 => east
  | 4 => inw
  | 5 => east
  | 6 => inw
  | 7 => up
  | 8 => west
  | 9 => west
  | 10 => west
  | 11 => up
  | 12 => east
  | 13 => east
  | 14 => east
  | 15 => east
  | 16 => dn
  | 17 => dn
  | 18 => dn
  | 19 => west
  | 20 => west
  | 21 => west
  | 22 => west
  | 23 => dn
  | 24 => east
  | 25 => east
  | 26 => east
  | 27 => east
  | 28 => east
  | 29 => up
  | 30 => up
  | 31 => up
  | 32 => up
  | 33 => up
  | 34 => up
  | _ => up

/-- **The oriented step from arrival phase `m` to arrival phase `m + 1`**, read
off the accepted `EowRoute.eowTailOffsets`. -/
def arrivalStep (m : Fin 5) : Tile.Geometry.Direction 3 :=
  match (m : ℕ) with
  | 0 => dn
  | 1 => dn
  | 2 => dn
  | 3 => dn
  | _ => east

/-! ## 6. The single wiring table

`port` is the source of truth for the six faces of every role. It is defined by
searching the step tables of section 5, so a seam is declared in exactly one
place and both of its endpoints read the same entry. -/

/-- Look a face up in a role's declared face list. A face absent from the list
is blank; this is the only way a port ever becomes `none`. -/
def faceOf (row : List (Tile.Geometry.Direction 3 × Glue))
    (d : Tile.Geometry.Direction 3) : GluePort Glue :=
  (row.find? fun e => e.1 = d).map (fun e => e.2)

/-- The intra-column seam faces of body phase `k`: the step to its successor and
the reverse of the step from its predecessor, both labelled with the phase index
**and** the column's history. Phase `0`'s outgoing seam is omitted here because
a hub exposes it on *both* micro faces, once per digit; that pair is written
directly into `faceList`. -/
def columnSeams (b borrow : Bool) (k : Fin 26) :
    List (Tile.Geometry.Direction 3 × Glue) :=
  (if h : 0 < (k : ℕ) ∧ (k : ℕ) < 25 then
      [(phaseStep b borrow ⟨(k : ℕ), h.2⟩, Glue.bodySeam ⟨(k : ℕ), h.2⟩ b borrow)]
    else []) ++
  (if h : 0 < (k : ℕ) then
      [((phaseStep b borrow ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩).opposite,
        Glue.bodySeam ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ b borrow)]
    else [])

/-- The two seam faces of head phase `k`, that is of end-of-word route index
`k + 2`. Its incoming face at `k = 0` is not a head seam but the hub's outward
end-of-word door, so it is written directly into `faceList`. -/
def headSeams (k : Fin 36) (borrow : Bool) :
    List (Tile.Geometry.Direction 3 × Glue) :=
  (if h : (k : ℕ) < 35 then
      [(headStep ⟨(k : ℕ) + 1, by omega⟩, Glue.headSeam ⟨(k : ℕ), h⟩ borrow)]
    else []) ++
  (if h : 0 < (k : ℕ) then
      [((headStep k).opposite,
        Glue.headSeam ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ borrow)]
    else [])

/-- The two seam faces of arrival phase `m`. -/
def arrivalSeams (m : Fin 6) : List (Tile.Geometry.Direction 3 × Glue) :=
  (if h : (m : ℕ) < 5 then
      [(arrivalStep ⟨(m : ℕ), h⟩, Glue.arrivalSeam ⟨(m : ℕ), h⟩)]
    else []) ++
  (if 0 < (m : ℕ) then
      [((arrivalStep ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩).opposite,
        Glue.arrivalSeam ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩)]
    else [])

/-- **The wiring table.** For each role, the complete list of its positive
faces: a face appears here exactly once, and every face absent from a role's row
is blank. This single function is the source of truth for the six faces of every
role; `port` is its lookup and every audit below quantifies over it.

Three rows deserve reading twice.

* `bodyPhase 0 b borrow` — the hub — mentions `borrow` and never `b`. Its three
  doors are all positive: the two micro reader doors, labelled once per digit,
  and the outward end-of-word door.
* `bodyPhase 25 b borrow` — the exit — hands `outBorrow b borrow` east, which is
  the only channel by which the next hub learns its own state.
* `seedStart` is the only seed role with a face that points into vacuum, and
  that face is the fixed initial borrow. -/
def faceList : Role → List (Tile.Geometry.Direction 3 × Glue)
  | .bodyPhase k b borrow =>
      (if (k : ℕ) = 0 then
        [(west, Glue.borrow borrow), (outw, Glue.eowDoor borrow),
          (up, Glue.bodySeam 0 false borrow), (dn, Glue.bodySeam 0 true borrow)]
      else []) ++
      (if (k : ℕ) = 25 then [(east, Glue.borrow (outBorrow b borrow))] else []) ++
      columnSeams b borrow k
  | .headPhase k borrow =>
      (if (k : ℕ) = 0 then [(inw, Glue.eowDoor borrow)] else []) ++
      (if (k : ℕ) = 35 then [(west, Glue.railStep)] else []) ++ headSeams k borrow
  | .railTile => [(east, Glue.railStep), (west, Glue.railStep)]
  | .railEndTile => [(east, Glue.railStep), (dn, Glue.railExit)]
  | .arrivalPhase m =>
      (if (m : ℕ) = 0 then [(up, Glue.railExit)] else []) ++
      (if (m : ℕ) = 5 then [(east, Glue.borrow true)] else []) ++ arrivalSeams m
  | .markerTile => [(outw, Glue.connectorStep), (inw, Glue.markerStep)]
  | .connectorTile => [(outw, Glue.markerStep), (inw, Glue.connectorStep)]
  | .stemTile => [(outw, Glue.stemStep), (inw, Glue.stemStep)]
  | .tipTile => [(outw, Glue.stemStep), (inw, Glue.claimEnter)]
  | .claimTile => [(outw, Glue.claimEnter)]
  | .seedStart => [(outw, Glue.seedStem), (east, Glue.borrow true)]
  | .seedCapWest => [(inw, Glue.seedStem), (east, Glue.seedLane)]
  | .seedFill => [(west, Glue.seedLane), (east, Glue.seedLane)]
  | .seedCapEast =>
      [(west, Glue.seedLane), (up, Glue.seedTurnSeam true),
        (dn, Glue.seedTurnSeam false)]
  | .seedGuard b =>
      [(west, Glue.seedLane), (east, Glue.seedLane),
        (bumpSide b, Glue.seedRise b)]
  | .seedConnector b =>
      [((bumpSide b).opposite, Glue.seedRise b), (inw, Glue.seedBumpSeam b)]
  | .seedBump b => [(outw, Glue.seedBumpSeam b)]
  | .seedTurn s =>
      [((bumpSide s).opposite, Glue.seedTurnSeam s), (east, Glue.seedElbowSeam s)]
  | .seedElbow s => [(west, Glue.seedElbowSeam s), (inw, Glue.seedDropSeam s)]
  | .seedBlocker s => [(outw, Glue.seedDropSeam s)]

/-- **The port assignment**: the six faces of a role, looked up in the wiring
table. -/
def port (r : Role) : Tile.Geometry.Direction 3 → GluePort Glue :=
  faceOf (faceList r)

/-- **The table is the source of truth**, in `iff` form: a role exposes glue `g`
on face `d` exactly when `(d, g)` is the first entry of that role's wiring row
for `d`. Both directions are definitional, which is the point: no second
description of the wiring exists. -/
theorem port_eq_some_iff (r : Role) (d : Tile.Geometry.Direction 3) (g : Glue) :
    port r d = some g ↔
      ((faceList r).find? fun e => e.1 = d) = some (d, g) := by
  constructor
  · intro h
    rw [port, faceOf, Option.map_eq_some_iff] at h
    obtain ⟨e, he, hge⟩ := h
    have hd : e.1 = d := by
      have := List.find?_some he
      simpa using this
    rw [he]
    obtain ⟨e1, e2⟩ := e
    simp only at hd hge
    rw [hd, hge]
  · intro h
    rw [port, faceOf, h]
    rfl

/-- **The tile represented by a role**: its six faces, read off the wiring
table. This is the only bridge from the role alphabet to `ATAM.TileType`. -/
def roleTile (r : Role) : TileType 3 (GluePort Glue) := port r

/-- The tile of a role is its wiring row, by definition. This is the `iff`
between the table and the tile, in its equational form. -/
@[simp] theorem roleTile_apply (r : Role) (d : Tile.Geometry.Direction 3) :
    roleTile r d = port r d := rfl

/-- **The tile set of the construction**: the image of the role alphabet. It
depends on no layout, width, initial value or coordinate. -/
def tileSet : Finset (TileType 3 (GluePort Glue)) :=
  Finset.image roleTile Finset.univ

/-- Every role's tile belongs to the tile set. -/
theorem roleTile_mem_tileSet (r : Role) : roleTile r ∈ tileSet :=
  Finset.mem_image_of_mem _ (Finset.mem_univ r)

/-- Every member of the tile set comes from a role. -/
theorem exists_role_of_mem_tileSet {t : TileType 3 (GluePort Glue)}
    (h : t ∈ tileSet) : ∃ r, roleTile r = t := by
  rw [tileSet, Finset.mem_image] at h
  obtain ⟨r, -, hr⟩ := h
  exact ⟨r, hr⟩

/-- **The hub role of a column that received borrow `borrow`.** A canonical
representative: the hub's tile does not depend on the digit parameter, which is
exactly the statement that a hub may not anticipate the digit it will read. -/
def hubRole (borrow : Bool) : Role := .bodyPhase 0 false borrow

/-- **The hub tile of a column that received borrow `borrow`.** -/
def hubTile (borrow : Bool) : TileType 3 (GluePort Glue) := roleTile (hubRole borrow)

/-- The hub tile is in the inventory. -/
theorem hubTile_mem_tileSet (borrow : Bool) : hubTile borrow ∈ tileSet :=
  roleTile_mem_tileSet _

/-! ## 7. Exact alphabet sizes -/

/-- **The glue alphabet has one hundred and ninety-nine labels.**
Kernel-checked, and constant: no width, initial value or coordinate enters the
count. -/
theorem card_glue : Fintype.card Glue = 199 := by rfl

/-- **The role alphabet has two hundred and five roles.** Kernel-checked and
constant. -/
theorem card_role : Fintype.card Role = 205 := by rfl

/-! ## 8. Inert bit parameters: the exact collapse characterization

`roleTile` is **not** injective, and this is the load-bearing fact of the hub
refactor rather than an accident of the encoding: the hub of a column is
literally the same tile whichever digit that column will turn out to read. This
section replaces the injectivity obligation by the gate's alternative — an exact
characterization of which parameter is inert at which phase, so that every
identification is declared and none is accidental. -/

/-- **Where the observed digit is live.** Every phase except the hub carries an
intra-column seam labelled with the observed digit, so the digit parameter is
live exactly away from phase `0`. -/
def bodyReadsBit (k : Fin 26) : Bool := 0 < (k : ℕ)

/-- **The exact collapse characterization for body roles.** Two body roles name
the same tile exactly when they have the same phase, the same incoming borrow,
and — away from the hub — the same observed digit. Both directions are decided
on the constant phase-and-history wiring table; no coordinate is decided. -/
theorem bodyPhase_tile_eq_iff :
    ∀ (k : Fin 26) (b borrow b' borrow' : Bool),
      roleTile (.bodyPhase k b borrow) = roleTile (.bodyPhase k b' borrow') ↔
        (borrow = borrow' ∧ (bodyReadsBit k = true → b = b')) := by
  decide

/-- **The hub does not depend on the digit it is about to read**, the fact that
makes the launch layer sound: the tile placed at a hub is determined by the
incoming borrow alone, so no placement anticipates an unobserved digit. -/
theorem bodyPhase_hub_tile_bit_independent (b b' borrow : Bool) :
    roleTile (.bodyPhase 0 b borrow) = roleTile (.bodyPhase 0 b' borrow) := rfl

/-- Every hub role names the canonical hub tile. -/
@[simp] theorem roleTile_bodyPhase_zero (b borrow : Bool) :
    roleTile (.bodyPhase 0 b borrow) = hubTile borrow := rfl

/-- **Consequently `roleTile` is not injective.** Recorded explicitly so that no
later module assumes an injection it does not have. -/
theorem roleTile_not_injective : ¬ Function.Injective roleTile := by
  intro h
  have := h (bodyPhase_hub_tile_bit_independent true false true)
  simp only [Role.bodyPhase.injEq] at this
  exact Bool.noConfusion this.2.1

/-- **Live parameters really are live.** Away from the hub the two digit values
name different tiles; the two borrow values name different tiles everywhere.
This is the converse half of the characterization, stated separately because it
is what forbids merging two roles that the construction distinguishes. -/
theorem bodyPhase_live_bit (k : Fin 26) (h : bodyReadsBit k = true) (borrow : Bool) :
    roleTile (.bodyPhase k true borrow) ≠ roleTile (.bodyPhase k false borrow) := by
  intro heq
  have := (bodyPhase_tile_eq_iff k true borrow false borrow).mp heq
  exact Bool.noConfusion (this.2 h)

/-- The incoming borrow is live at every phase, the hub included. -/
theorem bodyPhase_live_borrow (k : Fin 26) (b : Bool) :
    roleTile (.bodyPhase k b true) ≠ roleTile (.bodyPhase k b false) := by
  intro heq
  have := (bodyPhase_tile_eq_iff k b true b false).mp heq
  exact Bool.noConfusion this.1

/-! ## 9. The wiring audits

Every theorem in this section is decided on the constant wiring table of section
6 — `Role`, `Direction 3`, fixed `Fin n` phases and `Bool` digits only. No
coordinate, birth order, prefix or attachment property is decided anywhere. -/

/-- **Audit 2, body seams.** Each declared intra-column seam carries equal
labels on the two mate faces: phase `k` exposes `bodySeam k b borrow` along its
step and phase `k + 1` exposes the same label along the reverse step. At `k = 0`
this is exactly the reader-door statement: the hub exposes the digit-labelled
door on the micro face that digit's free branch occupies. -/
theorem seam_body :
    ∀ (b borrow : Bool) (k : Fin 25),
      port (.bodyPhase k.castSucc b borrow) (phaseStep b borrow k) =
          some (.bodySeam k b borrow) ∧
        port (.bodyPhase k.succ b borrow) (phaseStep b borrow k).opposite =
          some (.bodySeam k b borrow) := by
  decide

/-- **Audit 2, head seams.** The same statement for the end-of-word head, whose
role index `j` is route index `j + 2`. -/
theorem seam_head :
    ∀ (j : Fin 35) (borrow : Bool),
      port (.headPhase j.castSucc borrow) (headStep j.succ) =
          some (.headSeam j borrow) ∧
        port (.headPhase j.succ borrow) (headStep j.succ).opposite =
          some (.headSeam j borrow) := by
  decide

/-- **Audit 2, arrival seams.** The same statement for the arrival descent. -/
theorem seam_arrival :
    ∀ m : Fin 5,
      port (.arrivalPhase m.castSucc) (arrivalStep m) = some (.arrivalSeam m) ∧
        port (.arrivalPhase m.succ) (arrivalStep m).opposite =
          some (.arrivalSeam m) := by
  decide

/-- **Audit 2, the borrow chain.** The exit of a column exposes its outgoing
borrow east and the hub of the next column reads exactly that borrow west; the
arrival block launches a new row with the borrow set, which the next row's least
significant hub reads; and the seed's start tile launches the whole probe the
same way. This is the only channel that carries state between columns. -/
theorem seam_columnBorrow :
    ∀ b borrow : Bool,
      port (.bodyPhase 25 b borrow) east = some (.borrow (outBorrow b borrow)) ∧
        port (.bodyPhase 0 b (outBorrow b borrow)) west =
          some (.borrow (outBorrow b borrow)) ∧
        port (.arrivalPhase 5) east = some (.borrow true) ∧
        port (.bodyPhase 0 b true) west = some (.borrow true) ∧
        port .seedStart east = some (.borrow true) := by
  decide

/-- **Audit 2, the end-of-word door.** A hub exposes its outward door with the
borrow it received, and the first genuinely new end-of-word cell reads exactly
that label inward. Nothing else consumes the door. -/
theorem seam_eowDoor :
    ∀ b borrow : Bool,
      port (.bodyPhase 0 b borrow) outw = some (.eowDoor borrow) ∧
        port (.headPhase 0 borrow) inw = some (.eowDoor borrow) := by
  decide

/-- **Audit 2, the return path and the zero suffix.** The remaining declared
seams: seal to rail, rail to rail, rail to descent, descent into the arrival
block, marker to connector, connector to the next marker, stem to stem, stem to
tip, tip to the centre claim. -/
theorem seam_returnPath_and_suffix :
    ∀ borrow : Bool,
      port (.headPhase 35 borrow) west = some .railStep ∧
        port .railTile east = some .railStep ∧
        port .railTile west = some .railStep ∧
        port .railEndTile east = some .railStep ∧
        port .railEndTile dn = some .railExit ∧
        port (.arrivalPhase 0) up = some .railExit ∧
        port .markerTile inw = some .markerStep ∧
        port .connectorTile outw = some .markerStep ∧
        port .connectorTile inw = some .connectorStep ∧
        port .markerTile outw = some .connectorStep ∧
        port .stemTile inw = some .stemStep ∧
        port .stemTile outw = some .stemStep ∧
        port .tipTile outw = some .stemStep ∧
        port .tipTile inw = some .claimEnter ∧
        port .claimTile outw = some .claimEnter := by
  decide

/-- **Audit 2, the seed.** Every declared seam of the launch layer carries equal
labels on its two mate faces: start to western cap, cap into the backbone,
backbone to backbone, guard to bit connector, bit connector to bit bump, eastern
cap to sentinel turn, turn to elbow, elbow to sentinel blocker. -/
theorem seam_seed :
    ∀ b : Bool,
      port .seedStart outw = some .seedStem ∧
        port .seedCapWest inw = some .seedStem ∧
        port .seedCapWest east = some .seedLane ∧
        port .seedFill west = some .seedLane ∧
        port .seedFill east = some .seedLane ∧
        port (.seedGuard b) west = some .seedLane ∧
        port (.seedGuard b) east = some .seedLane ∧
        port .seedCapEast west = some .seedLane ∧
        port (.seedGuard b) (bumpSide b) = some (.seedRise b) ∧
        port (.seedConnector b) (bumpSide b).opposite = some (.seedRise b) ∧
        port (.seedConnector b) inw = some (.seedBumpSeam b) ∧
        port (.seedBump b) outw = some (.seedBumpSeam b) ∧
        port .seedCapEast (bumpSide b) = some (.seedTurnSeam b) ∧
        port (.seedTurn b) (bumpSide b).opposite = some (.seedTurnSeam b) ∧
        port (.seedTurn b) east = some (.seedElbowSeam b) ∧
        port (.seedElbow b) west = some (.seedElbowSeam b) ∧
        port (.seedElbow b) inw = some (.seedDropSeam b) ∧
        port (.seedBlocker b) outw = some (.seedDropSeam b) := by
  decide

/-- **Audit 4, body.** Every declared intra-column seam retains positive glue:
port safety has not blanked any of them. This is audit 2 pushed through the
strength-one physics. -/
theorem bond_pos_body :
    ∀ (b borrow : Bool) (k : Fin 25),
      0 < physics.bond (port (.bodyPhase k.castSucc b borrow) (phaseStep b borrow k))
        (port (.bodyPhase k.succ b borrow) (phaseStep b borrow k).opposite) := by
  intro b borrow k
  obtain ⟨h1, h2⟩ := seam_body b borrow k
  rw [h1, h2]
  simp [GluePhysics.bond]

/-- **Audit 4, head.** -/
theorem bond_pos_head :
    ∀ (j : Fin 35) (borrow : Bool),
      0 < physics.bond (port (.headPhase j.castSucc borrow) (headStep j.succ))
        (port (.headPhase j.succ borrow) (headStep j.succ).opposite) := by
  intro j borrow
  obtain ⟨h1, h2⟩ := seam_head j borrow
  rw [h1, h2]
  simp [GluePhysics.bond]

/-- **Audit 4, arrival.** -/
theorem bond_pos_arrival :
    ∀ m : Fin 5,
      0 < physics.bond (port (.arrivalPhase m.castSucc) (arrivalStep m))
        (port (.arrivalPhase m.succ) (arrivalStep m).opposite) := by
  intro m
  obtain ⟨h1, h2⟩ := seam_arrival m
  rw [h1, h2]
  simp [GluePhysics.bond]

/-- **Audit 4, the borrow chain and the end-of-word door.** The two seams that
carry state out of a column both retain positive glue. -/
theorem bond_pos_state :
    ∀ b borrow : Bool,
      0 < physics.bond (port (.bodyPhase 25 b borrow) east)
          (port (.bodyPhase 0 b (outBorrow b borrow)) west) ∧
        0 < physics.bond (port (.bodyPhase 0 b borrow) outw)
          (port (.headPhase 0 borrow) inw) := by
  intro b borrow
  obtain ⟨h1, h2, -, -, -⟩ := seam_columnBorrow b borrow
  obtain ⟨h3, h4⟩ := seam_eowDoor b borrow
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; simp [GluePhysics.bond]
  · rw [h3, h4]; simp [GluePhysics.bond]

/-- **Audit 4, the zero suffix, the stem and the claim.** The seams that carry
the construction past its last decrement all retain positive glue. -/
theorem bond_pos_suffix :
    0 < physics.bond (port .markerTile inw) (port .connectorTile outw) ∧
      0 < physics.bond (port .connectorTile inw) (port .markerTile outw) ∧
      0 < physics.bond (port .stemTile inw) (port .stemTile outw) ∧
      0 < physics.bond (port .stemTile inw) (port .tipTile outw) ∧
      0 < physics.bond (port .tipTile inw) (port .claimTile outw) := by
  obtain ⟨-, -, -, -, -, -, hm, hc, hcs, hmo, hsi, hso, hto, hti, hcl⟩ :=
    seam_returnPath_and_suffix true
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm, hc]; simp [GluePhysics.bond]
  · rw [hcs, hmo]; simp [GluePhysics.bond]
  · rw [hsi, hso]; simp [GluePhysics.bond]
  · rw [hsi, hto]; simp [GluePhysics.bond]
  · rw [hti, hcl]; simp [GluePhysics.bond]

/-- **Audit 4, the seed.** Every declared seam of the launch layer retains
positive glue, so the seed's own connectivity certificate is available before any
dynamic statement is attempted. -/
theorem bond_pos_seed :
    ∀ b : Bool,
      0 < physics.bond (port .seedStart outw) (port .seedCapWest inw) ∧
        0 < physics.bond (port .seedCapWest east) (port .seedFill west) ∧
        0 < physics.bond (port .seedFill east) (port .seedFill west) ∧
        0 < physics.bond (port (.seedGuard b) (bumpSide b))
          (port (.seedConnector b) (bumpSide b).opposite) ∧
        0 < physics.bond (port (.seedConnector b) inw) (port (.seedBump b) outw) ∧
        0 < physics.bond (port .seedCapEast (bumpSide b))
          (port (.seedTurn b) (bumpSide b).opposite) ∧
        0 < physics.bond (port (.seedTurn b) east) (port (.seedElbow b) west) ∧
        0 < physics.bond (port (.seedElbow b) inw) (port (.seedBlocker b) outw) := by
  decide

/-- **The glue labels that the drawn geometry actually uses.** The two remaining
labels belong to the zero-result branch, whose geometry is residual, so no drawn
face carries them yet. Listing them here rather than deleting them keeps the
alphabet complete and makes the residual explicit. -/
def usedGlue : Glue → Bool
  | .zeroEnter => false
  | .tipEnter => false
  | _ => true

/-- The face of a role is blank, or carries a label of the drawn geometry. -/
def portUsed (r : Role) (d : Tile.Geometry.Direction 3) : Bool :=
  match port r d with
  | none => true
  | some g => usedGlue g

/-- Audit 1 on the body family. -/
theorem declared_use_body :
    ∀ (k : Fin 26) (b borrow : Bool) (d : Tile.Geometry.Direction 3),
      portUsed (.bodyPhase k b borrow) d = true := by
  decide

/-- Audit 1 on the end-of-word head. -/
theorem declared_use_head :
    ∀ (k : Fin 36) (borrow : Bool) (d : Tile.Geometry.Direction 3),
      portUsed (.headPhase k borrow) d = true := by
  decide

/-- Audit 1 on the arrival descent. -/
theorem declared_use_arrival :
    ∀ (m : Fin 6) (d : Tile.Geometry.Direction 3),
      portUsed (.arrivalPhase m) d = true := by
  decide

/-- Audit 1 on the single-cell and seed families. -/
theorem declared_use_singletons :
    ∀ (b : Bool) (d : Tile.Geometry.Direction 3),
      portUsed .railTile d = true ∧ portUsed .railEndTile d = true ∧
        portUsed .markerTile d = true ∧
        portUsed .connectorTile d = true ∧ portUsed .stemTile d = true ∧
        portUsed .tipTile d = true ∧ portUsed .claimTile d = true ∧
        portUsed .seedStart d = true ∧ portUsed .seedCapWest d = true ∧
        portUsed .seedFill d = true ∧ portUsed .seedCapEast d = true ∧
        portUsed (.seedGuard b) d = true ∧ portUsed (.seedConnector b) d = true ∧
        portUsed (.seedBump b) d = true ∧ portUsed (.seedTurn b) d = true ∧
        portUsed (.seedElbow b) d = true ∧ portUsed (.seedBlocker b) d = true := by
  decide

/-- **Audit 1.** Every positive face of every role carries a label with a
declared use: an intra-column state seam, a hub door, the borrow chain, a head,
return-path or zero-suffix seam, the claim input, or a seam of the launch layer.
No face carries an undeclared label. -/
theorem declared_use :
    ∀ (r : Role) (d : Tile.Geometry.Direction 3), portUsed r d = true := by
  intro r d
  cases r with
  | bodyPhase k b borrow => exact declared_use_body k b borrow d
  | headPhase k borrow => exact declared_use_head k borrow d
  | railTile => exact (declared_use_singletons true d).1
  | railEndTile => exact (declared_use_singletons true d).2.1
  | arrivalPhase m => exact declared_use_arrival m d
  | markerTile => exact (declared_use_singletons true d).2.2.1
  | connectorTile => exact (declared_use_singletons true d).2.2.2.1
  | stemTile => exact (declared_use_singletons true d).2.2.2.2.1
  | tipTile => exact (declared_use_singletons true d).2.2.2.2.2.1
  | claimTile => exact (declared_use_singletons true d).2.2.2.2.2.2.1
  | seedStart => exact (declared_use_singletons true d).2.2.2.2.2.2.2.1
  | seedCapWest => exact (declared_use_singletons true d).2.2.2.2.2.2.2.2.1
  | seedFill => exact (declared_use_singletons true d).2.2.2.2.2.2.2.2.2.1
  | seedCapEast => exact (declared_use_singletons true d).2.2.2.2.2.2.2.2.2.2.1
  | seedGuard b => exact (declared_use_singletons b d).2.2.2.2.2.2.2.2.2.2.2.1
  | seedConnector b =>
      exact (declared_use_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedBump b => exact (declared_use_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedTurn b =>
      exact (declared_use_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedElbow b =>
      exact (declared_use_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedBlocker b =>
      exact (declared_use_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The elimination form of audit 1: the label on any positive face is used. -/
theorem usedGlue_of_port {r : Role} {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port r d = some g) : usedGlue g = true := by
  have := declared_use r d
  rw [portUsed, h] at this
  exact this

/-- **Audit 3, the asymmetry that makes occupancy the selector.** All three hub
doors are positive outputs carrying the hub's own state label, while every
blocker's face toward the hub it blocks is blank.

The blockers are: the previous row's bit bump (`bodyPhase 13`) and guard
(`bodyPhase 15`) for an ordinary hub, the two copied end-of-word delimiters
(head phases `10` and `22`, that is route indices `12` and `24`) for the
end-of-word hub, and the seed's bump, guard and sentinel blockers for row zero.
The direction of each blank face is the direction from the blocker toward the
hub, not an arbitrary face. -/
theorem blocker_blank_hub_positive :
    ∀ b borrow : Bool,
      port (.bodyPhase 0 b borrow) outw = some (.eowDoor borrow) ∧
        port (.bodyPhase 0 b borrow) (micro b) = some (.bodySeam 0 b borrow) ∧
        port (.bodyPhase 0 b borrow) (bumpSide b) =
          some (.bodySeam 0 (!b) borrow) ∧
        port (.bodyPhase 13 b borrow) (bumpSide (outBit b borrow)).opposite = none ∧
        port (.bodyPhase 15 b borrow) inw = none ∧
        port (.headPhase 10 borrow) dn = none ∧
        port (.headPhase 22 borrow) up = none ∧
        port (.seedGuard b) inw = none ∧
        port (.seedBump b) (bumpSide b).opposite = none ∧
        port (.seedBlocker b) (bumpSide b).opposite = none := by
  decide

/-! ## 10. Audit 5: no undeclared pair of faces can bond

A brute-force decision over `Role × Role × Direction` is `205² × 6` cases and
exceeds the elaborator's recursion depth; raising it is forbidden and would in
any case only hide the size. The audit is therefore proved **structurally**, and
the statement is not weakened: a bond still has to exhibit one common label
whose two faces are declared entries of the two roles' wiring rows, in families
declared to own that label.

The two mechanisms are independent of the alphabet's size:

* nothing outside the table can appear on a face, because `port` is a lookup in
  `faceList` — `port_mem_faceList`;
* a label can only be exposed by a role of a family declared to own it —
  `port_family_ok_all`, which quantifies over `Role × Direction` alone. -/

/-- A face is positive only if it is a declared entry of that role's wiring
row. Nothing outside the table can appear on a face. -/
theorem port_mem_faceList {r : Role} {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port r d = some g) : (d, g) ∈ faceList r := by
  rw [port_eq_some_iff] at h
  exact List.mem_of_find?_eq_some h

/-- **The families of the construction.** Body, end-of-word head, return path,
marker rail, stem-and-claim, and the launch layer. -/
def roleFamily : Role → Fin 6
  | .bodyPhase _ _ _ => 0
  | .headPhase _ _ => 1
  | .railTile => 2
  | .railEndTile => 2
  | .arrivalPhase _ => 2
  | .markerTile => 3
  | .connectorTile => 3
  | .stemTile => 4
  | .tipTile => 4
  | .claimTile => 4
  | .seedStart => 5
  | .seedCapWest => 5
  | .seedFill => 5
  | .seedCapEast => 5
  | .seedGuard _ => 5
  | .seedConnector _ => 5
  | .seedBump _ => 5
  | .seedTurn _ => 5
  | .seedElbow _ => 5
  | .seedBlocker _ => 5

/-- **Which families may expose a label.** All but three labels are owned by a
single family; the exceptions are the declared cross-family seams. The borrow
chain is exposed by a column exit and a hub, by the arrival block that launches
a new row, and by the seed's start tile that launches the whole probe. The
end-of-word door is exposed by a hub and read by the head. The rail step joins
the head's seal to the rail. -/
def glueFamilies : Glue → List (Fin 6)
  | .bodySeam _ _ _ => [0]
  | .eowDoor _ => [0, 1]
  | .borrow _ => [0, 2, 5]
  | .headSeam _ _ => [1]
  | .railStep => [1, 2]
  | .railExit => [2]
  | .arrivalSeam _ => [2]
  | .markerStep => [3]
  | .connectorStep => [3]
  | .stemStep => [4]
  | .claimEnter => [4]
  | .seedStem => [5]
  | .seedLane => [5]
  | .seedRise _ => [5]
  | .seedBumpSeam _ => [5]
  | .seedTurnSeam _ => [5]
  | .seedElbowSeam _ => [5]
  | .seedDropSeam _ => [5]
  | _ => []

/-- A face is blank, or carries a label its role's family is declared to own. -/
def portFamilyOk (r : Role) (d : Tile.Geometry.Direction 3) : Bool :=
  match port r d with
  | none => true
  | some g => (glueFamilies g).contains (roleFamily r)

/-- Family agreement on the body. -/
theorem port_family_ok_body :
    ∀ (k : Fin 26) (b borrow : Bool) (d : Tile.Geometry.Direction 3),
      portFamilyOk (.bodyPhase k b borrow) d = true := by
  decide

/-- Family agreement on the end-of-word head. -/
theorem port_family_ok_head :
    ∀ (k : Fin 36) (borrow : Bool) (d : Tile.Geometry.Direction 3),
      portFamilyOk (.headPhase k borrow) d = true := by
  decide

/-- Family agreement on the arrival descent. -/
theorem port_family_ok_arrival :
    ∀ (m : Fin 6) (d : Tile.Geometry.Direction 3),
      portFamilyOk (.arrivalPhase m) d = true := by
  decide

/-- Family agreement on the single-cell and seed families. -/
theorem port_family_ok_singletons :
    ∀ (b : Bool) (d : Tile.Geometry.Direction 3),
      portFamilyOk .railTile d = true ∧ portFamilyOk .railEndTile d = true ∧
        portFamilyOk .markerTile d = true ∧ portFamilyOk .connectorTile d = true ∧
        portFamilyOk .stemTile d = true ∧ portFamilyOk .tipTile d = true ∧
        portFamilyOk .claimTile d = true ∧ portFamilyOk .seedStart d = true ∧
        portFamilyOk .seedCapWest d = true ∧ portFamilyOk .seedFill d = true ∧
        portFamilyOk .seedCapEast d = true ∧ portFamilyOk (.seedGuard b) d = true ∧
        portFamilyOk (.seedConnector b) d = true ∧
        portFamilyOk (.seedBump b) d = true ∧ portFamilyOk (.seedTurn b) d = true ∧
        portFamilyOk (.seedElbow b) d = true ∧
        portFamilyOk (.seedBlocker b) d = true := by
  decide

/-- **Family agreement.** Every positive face carries a label whose declared
owner list contains that face's own role family. Quantified over
`Role × Direction` only, so it never touches the quadratic pair space. -/
theorem port_family_ok_all :
    ∀ (r : Role) (d : Tile.Geometry.Direction 3), portFamilyOk r d = true := by
  intro r d
  cases r with
  | bodyPhase k b borrow => exact port_family_ok_body k b borrow d
  | headPhase k borrow => exact port_family_ok_head k borrow d
  | railTile => exact (port_family_ok_singletons true d).1
  | railEndTile => exact (port_family_ok_singletons true d).2.1
  | arrivalPhase m => exact port_family_ok_arrival m d
  | markerTile => exact (port_family_ok_singletons true d).2.2.1
  | connectorTile => exact (port_family_ok_singletons true d).2.2.2.1
  | stemTile => exact (port_family_ok_singletons true d).2.2.2.2.1
  | tipTile => exact (port_family_ok_singletons true d).2.2.2.2.2.1
  | claimTile => exact (port_family_ok_singletons true d).2.2.2.2.2.2.1
  | seedStart => exact (port_family_ok_singletons true d).2.2.2.2.2.2.2.1
  | seedCapWest => exact (port_family_ok_singletons true d).2.2.2.2.2.2.2.2.1
  | seedFill => exact (port_family_ok_singletons true d).2.2.2.2.2.2.2.2.2.1
  | seedCapEast => exact (port_family_ok_singletons true d).2.2.2.2.2.2.2.2.2.2.1
  | seedGuard b => exact (port_family_ok_singletons b d).2.2.2.2.2.2.2.2.2.2.2.1
  | seedConnector b =>
      exact (port_family_ok_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedBump b =>
      exact (port_family_ok_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedTurn b =>
      exact (port_family_ok_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedElbow b =>
      exact (port_family_ok_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | seedBlocker b =>
      exact (port_family_ok_singletons b d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The elimination form of family agreement. -/
theorem roleFamily_mem_glueFamilies {r : Role} {d : Tile.Geometry.Direction 3}
    {g : Glue} (h : port r d = some g) :
    roleFamily r ∈ glueFamilies g := by
  have hok := port_family_ok_all r d
  rw [portFamilyOk, h] at hok
  simpa using hok

/-- **Audit 5.** Two role faces bond only along a **declared** seam: a bond
exhibits one common label, that label sits on a declared entry of each role's
wiring row, both labels are labels the drawn geometry uses, and both roles
belong to a family declared to own the label. No other pair of faces can bond,
because no face carries an undeclared label and no family exposes a label it
does not own. -/
theorem bond_only_declared {r r' : Role} {d : Tile.Geometry.Direction 3}
    (h : 0 < physics.bond (port r d) (port r' d.opposite)) :
    ∃ g, port r d = some g ∧ port r' d.opposite = some g ∧
      (d, g) ∈ faceList r ∧ (d.opposite, g) ∈ faceList r' ∧
      usedGlue g = true ∧
      roleFamily r ∈ glueFamilies g ∧ roleFamily r' ∈ glueFamilies g := by
  obtain ⟨g, hg, hg'⟩ := (bond_pos_iff _ _).mp h
  exact ⟨g, hg, hg', port_mem_faceList hg, port_mem_faceList hg',
    usedGlue_of_port hg, roleFamily_mem_glueFamilies hg,
    roleFamily_mem_glueFamilies hg'⟩

/-- **Cross-family bonds are exactly the three declared ones.** Every other
label is owned by a single family, so a bond between different families can only
be the borrow chain, the end-of-word door, or the head's entry into the return
rail. -/
theorem cross_family_bond {r r' : Role} {d : Tile.Geometry.Direction 3}
    (h : 0 < physics.bond (port r d) (port r' d.opposite))
    (hne : roleFamily r ≠ roleFamily r') :
    ∃ g, port r d = some g ∧ port r' d.opposite = some g ∧
      ((∃ live, g = .borrow live) ∨ g = .railStep ∨ ∃ bw, g = .eowDoor bw) := by
  obtain ⟨g, hg, hg', -, -, -, hf, hf'⟩ := bond_only_declared h
  refine ⟨g, hg, hg', ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have : glueFamilies g = [roleFamily r] := by
    cases g <;> simp_all [glueFamilies]
  rw [this] at hf'
  simp only [List.mem_singleton] at hf'
  exact hne hf'.symm

/-! ## 11. The unique consumers of the three launch labels

The launch layer needs one more kind of constant fact than the audits above: not
merely that a label is owned by a declared family, but that a *single tile* in
the whole inventory reads it on a given face. These three theorems are what turn
"some tile might attach" into "exactly this tile attaches", and each is decided
on `Role` alone.

Each is assembled from one decision per role family. A single decision over the
whole of `Role` is not attempted: enumerating a two-hundred-role `Fintype` in
one `Decidable` evaluation exceeds the elaborator's default recursion budget,
and raising that budget is forbidden. Splitting by family is not a weakening —
`cases r` is exhaustive, so every role is still covered. -/

/-- The body family's reading of the borrow chain: a body face exposing a
borrow west is a hub, and its tile is the hub tile of exactly that borrow. -/
theorem launch_body_west :
    ∀ (k : Fin 26) (b borrow bw : Bool),
      port (.bodyPhase k b borrow) west = some (.borrow bw) →
        roleTile (.bodyPhase k b borrow) = hubTile bw := by
  decide

/-- The body family's reading of a reader door: a body face exposing the door
label of digit `b` on the side facing back through that door is the branch cell
of exactly that history. -/
theorem launch_body_door :
    ∀ (k : Fin 26) (b borrow b₀ borrow₀ : Bool),
      port (.bodyPhase k b borrow) (micro b₀).opposite =
          some (.bodySeam 0 b₀ borrow₀) →
        roleTile (.bodyPhase k b borrow) = roleTile (.bodyPhase 1 b₀ borrow₀) := by
  decide

/-- No body face reads an end-of-word door inward: the door is a hub's outward
output, and the body never consumes it. -/
theorem launch_body_inw :
    ∀ (k : Fin 26) (b borrow borrow₀ : Bool),
      port (.bodyPhase k b borrow) inw ≠ some (.eowDoor borrow₀) := by
  decide

/-- No head face reads the borrow chain west. -/
theorem launch_head_west :
    ∀ (k : Fin 36) (borrow bw : Bool),
      port (.headPhase k borrow) west ≠ some (.borrow bw) := by
  decide

/-- No head face reads a reader door. -/
theorem launch_head_door :
    ∀ (k : Fin 36) (borrow b₀ borrow₀ : Bool),
      port (.headPhase k borrow) (micro b₀).opposite ≠
        some (.bodySeam 0 b₀ borrow₀) := by
  decide

/-- The head family's reading of the end-of-word door: the only head face that
consumes it is the head's own entry cell, at exactly that borrow. -/
theorem launch_head_inw :
    ∀ (k : Fin 36) (borrow borrow₀ : Bool),
      port (.headPhase k borrow) inw = some (.eowDoor borrow₀) →
        roleTile (.headPhase k borrow) = roleTile (.headPhase 0 borrow₀) := by
  decide

/-- The arrival descent reads none of the three launch labels. -/
theorem launch_arrival :
    ∀ (m : Fin 6) (bw b₀ borrow₀ : Bool),
      port (.arrivalPhase m) west ≠ some (.borrow bw) ∧
        port (.arrivalPhase m) (micro b₀).opposite ≠
          some (.bodySeam 0 b₀ borrow₀) ∧
        port (.arrivalPhase m) inw ≠ some (.eowDoor borrow₀) := by
  decide

/-- **An enumeration of every role outside the body, head and arrival
families.** It exists only so that the launch-label audit of those families can
be stated as one decidable statement over a small index, instead of a deeply
nested conjunction whose instance synthesis exceeds the default budget. The
`Bool` argument supplies the digit of the six bit-indexed launch roles. -/
def nonColumnRole (s : Bool) : Fin 17 → Role
  | 0 => .railTile
  | 1 => .railEndTile
  | 2 => .markerTile
  | 3 => .connectorTile
  | 4 => .stemTile
  | 5 => .tipTile
  | 6 => .claimTile
  | 7 => .seedStart
  | 8 => .seedCapWest
  | 9 => .seedFill
  | 10 => .seedCapEast
  | 11 => .seedGuard s
  | 12 => .seedConnector s
  | 13 => .seedBump s
  | 14 => .seedTurn s
  | 15 => .seedElbow s
  | _ => .seedBlocker s

/-- No role of the return rail, the zero suffix, the stem, the claim or the
launch layer reads any of the three launch labels. -/
theorem launch_others :
    ∀ (i : Fin 17) (s bw b₀ borrow₀ : Bool),
      port (nonColumnRole s i) west ≠ some (.borrow bw) ∧
        port (nonColumnRole s i) (micro b₀).opposite ≠
          some (.bodySeam 0 b₀ borrow₀) ∧
        port (nonColumnRole s i) inw ≠ some (.eowDoor borrow₀) := by
  decide

/-- **The borrow chain has one reader.** Any role exposing the borrow `bw` on
its west face names the hub tile of that borrow. Together with the fact that the
seed's start tile is the only seed face pointing into vacuum, this is what makes
the first attachment unique. -/
theorem west_borrow_unique (r : Role) (bw : Bool)
    (h : port r west = some (.borrow bw)) : roleTile r = hubTile bw := by
  cases r with
  | bodyPhase k b borrow => exact launch_body_west k b borrow bw h
  | headPhase k borrow => exact absurd h (launch_head_west k borrow bw)
  | arrivalPhase m => exact absurd h (launch_arrival m bw true true).1
  | railTile => exact absurd h (launch_others 0 true bw true true).1
  | railEndTile => exact absurd h (launch_others 1 true bw true true).1
  | markerTile => exact absurd h (launch_others 2 true bw true true).1
  | connectorTile => exact absurd h (launch_others 3 true bw true true).1
  | stemTile => exact absurd h (launch_others 4 true bw true true).1
  | tipTile => exact absurd h (launch_others 5 true bw true true).1
  | claimTile => exact absurd h (launch_others 6 true bw true true).1
  | seedStart => exact absurd h (launch_others 7 true bw true true).1
  | seedCapWest => exact absurd h (launch_others 8 true bw true true).1
  | seedFill => exact absurd h (launch_others 9 true bw true true).1
  | seedCapEast => exact absurd h (launch_others 10 true bw true true).1
  | seedGuard s => exact absurd h (launch_others 11 s bw true true).1
  | seedConnector s => exact absurd h (launch_others 12 s bw true true).1
  | seedBump s => exact absurd h (launch_others 13 s bw true true).1
  | seedTurn s => exact absurd h (launch_others 14 s bw true true).1
  | seedElbow s => exact absurd h (launch_others 15 s bw true true).1
  | seedBlocker s => exact absurd h (launch_others 16 s bw true true).1

/-- **A reader door has one consumer.** Any role exposing `bodySeam 0 b borrow`
on the face pointing back at the hub through the door of digit `b` names the
branch tile of that history. The hub itself is excluded, because its face on
that side carries the *other* digit's label. -/
theorem probe_branch_unique (r : Role) (b borrow : Bool)
    (h : port r (micro b).opposite = some (.bodySeam 0 b borrow)) :
    roleTile r = roleTile (.bodyPhase 1 b borrow) := by
  cases r with
  | bodyPhase k b' borrow' => exact launch_body_door k b' borrow' b borrow h
  | headPhase k borrow' => exact absurd h (launch_head_door k borrow' b borrow)
  | arrivalPhase m => exact absurd h (launch_arrival m true b borrow).2.1
  | railTile => exact absurd h (launch_others 0 true true b borrow).2.1
  | railEndTile => exact absurd h (launch_others 1 true true b borrow).2.1
  | markerTile => exact absurd h (launch_others 2 true true b borrow).2.1
  | connectorTile => exact absurd h (launch_others 3 true true b borrow).2.1
  | stemTile => exact absurd h (launch_others 4 true true b borrow).2.1
  | tipTile => exact absurd h (launch_others 5 true true b borrow).2.1
  | claimTile => exact absurd h (launch_others 6 true true b borrow).2.1
  | seedStart => exact absurd h (launch_others 7 true true b borrow).2.1
  | seedCapWest => exact absurd h (launch_others 8 true true b borrow).2.1
  | seedFill => exact absurd h (launch_others 9 true true b borrow).2.1
  | seedCapEast => exact absurd h (launch_others 10 true true b borrow).2.1
  | seedGuard s => exact absurd h (launch_others 11 s true b borrow).2.1
  | seedConnector s => exact absurd h (launch_others 12 s true b borrow).2.1
  | seedBump s => exact absurd h (launch_others 13 s true b borrow).2.1
  | seedTurn s => exact absurd h (launch_others 14 s true b borrow).2.1
  | seedElbow s => exact absurd h (launch_others 15 s true b borrow).2.1
  | seedBlocker s => exact absurd h (launch_others 16 s true b borrow).2.1

/-- **The end-of-word door has one consumer.** Any role exposing `eowDoor
borrow` on its inward face names the first genuinely new end-of-word cell of a
row whose borrow survived to that point. -/
theorem eow_entry_unique (r : Role) (borrow : Bool)
    (h : port r inw = some (.eowDoor borrow)) :
    roleTile r = roleTile (.headPhase 0 borrow) := by
  cases r with
  | bodyPhase k b borrow' => exact absurd h (launch_body_inw k b borrow' borrow)
  | headPhase k borrow' => exact launch_head_inw k borrow' borrow h
  | arrivalPhase m => exact absurd h (launch_arrival m true true borrow).2.2
  | railTile => exact absurd h (launch_others 0 true true true borrow).2.2
  | railEndTile => exact absurd h (launch_others 1 true true true borrow).2.2
  | markerTile => exact absurd h (launch_others 2 true true true borrow).2.2
  | connectorTile => exact absurd h (launch_others 3 true true true borrow).2.2
  | stemTile => exact absurd h (launch_others 4 true true true borrow).2.2
  | tipTile => exact absurd h (launch_others 5 true true true borrow).2.2
  | claimTile => exact absurd h (launch_others 6 true true true borrow).2.2
  | seedStart => exact absurd h (launch_others 7 true true true borrow).2.2
  | seedCapWest => exact absurd h (launch_others 8 true true true borrow).2.2
  | seedFill => exact absurd h (launch_others 9 true true true borrow).2.2
  | seedCapEast => exact absurd h (launch_others 10 true true true borrow).2.2
  | seedGuard s => exact absurd h (launch_others 11 s true true borrow).2.2
  | seedConnector s => exact absurd h (launch_others 12 s true true borrow).2.2
  | seedBump s => exact absurd h (launch_others 13 s true true borrow).2.2
  | seedTurn s => exact absurd h (launch_others 14 s true true borrow).2.2
  | seedElbow s => exact absurd h (launch_others 15 s true true borrow).2.2
  | seedBlocker s => exact absurd h (launch_others 16 s true true borrow).2.2

/-! ## 12. The named faces as lattice vectors

The six frame directions of section 4 spelled out, so that a geometric step can
be compared with a face without unfolding `Direction.step` at each use. -/

/-- The east face as a lattice vector. -/
theorem east_step : east.step = Layout.pt 1 0 0 := by
  funext i; fin_cases i <;>
    simp [east, Layout.pt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]

/-- The west face as a lattice vector. -/
theorem west_step : west.step = Layout.pt (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [west, Layout.pt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]

/-- The inward face as a lattice vector. -/
theorem inw_step : inw.step = Layout.pt 0 (-1) 0 := by
  funext i; fin_cases i <;>
    simp [inw, Layout.pt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]

/-- The outward face as a lattice vector. -/
theorem outw_step : outw.step = Layout.pt 0 1 0 := by
  funext i; fin_cases i <;>
    simp [outw, Layout.pt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]

/-- The upward micro face as a lattice vector. -/
theorem up_step : up.step = Layout.pt 0 0 1 := by
  funext i; fin_cases i <;>
    simp [up, Layout.pt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]

/-- The downward micro face as a lattice vector. -/
theorem dn_step : dn.step = Layout.pt 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [dn, Layout.pt, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]

/-- **The blocked micro door as a lattice vector.** One step along `bumpSide b`
moves `z` by exactly the sign the digit names, which is the bridge between the
inventory's face names and `Geometry.signOf`. -/
theorem bumpSide_step (b : Bool) :
    (bumpSide b).step = Layout.pt 0 0 (Geometry.signOf b) := by
  cases b <;>
    (funext i; fin_cases i <;>
      simp [bumpSide, up, dn, Layout.pt, Geometry.signOf,
        Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient])

/-! ## 13. Role assignment for the accepted geometry

Which role sits on which generated cell. Three cells of the end-of-word route
carry **body** roles rather than route roles, because the accepted geometry
proves what they are: route index `0` is the last column's exit
(`EowRoute.head?_eowRoute`), route index `1` is the end-of-word hub — an
ordinary hub, whose door test is exactly what selects the end-of-word
continuation — and the final route index is the next row's hub
(`EowRoute.getLast?_eowRoute`). The assignment records that rather than
inventing a second tile for any of them. -/

/-- **The role of body phase `k`** of a column that observed `b` under incoming
borrow `borrow`. -/
def bodyRole (b borrow : Bool) (k : Fin 26) : Role := .bodyPhase k b borrow

/-- **The role of route index `t`** of the end-of-word route of a `width`-wide
row whose last ordinary column observed `bLast` under incoming borrow
`borrowLast`.

Index `0`, index `1` and index `4 * width + 51` are the three shared cells and
receive body roles. Indices outside `0 … 4 * width + 51` are unconstrained: the
modular reductions below only keep the definition total. -/
def routeRole (width : ℕ) (bLast borrowLast : Bool) (t : ℕ) : Role :=
  if t = 0 then .bodyPhase 25 bLast borrowLast
  else if t = 1 then hubRole (outBorrow bLast borrowLast)
  else if t ≤ 37 then
    .headPhase ⟨(t - 2) % 36, Nat.mod_lt _ (by omega)⟩
      (outBorrow bLast borrowLast)
  else if t ≤ 4 * width + 43 then .railTile
  else if t = 4 * width + 44 then .railEndTile
  else if t ≤ 4 * width + 50 then
    .arrivalPhase ⟨(t - (4 * width + 45)) % 6, Nat.mod_lt _ (by omega)⟩
  else hubRole true

/-- The route's first cell carries the last column's exit role. -/
@[simp] theorem routeRole_zero (width : ℕ) (bLast borrowLast : Bool) :
    routeRole width bLast borrowLast 0 = .bodyPhase 25 bLast borrowLast := rfl

/-- The route's second cell is the end-of-word hub, an ordinary hub carrying the
borrow the last ordinary column handed east. -/
@[simp] theorem routeRole_one (width : ℕ) (bLast borrowLast : Bool) :
    routeRole width bLast borrowLast 1 = hubRole (outBorrow bLast borrowLast) := rfl

/-- Route indices `2 … 37` carry head roles, shifted by two. -/
theorem routeRole_head (width : ℕ) (bLast borrowLast : Bool) {t : ℕ}
    (h1 : 2 ≤ t) (h2 : t ≤ 37) :
    routeRole width bLast borrowLast t =
      .headPhase ⟨t - 2, by omega⟩ (outBorrow bLast borrowLast) := by
  rw [routeRole, if_neg (by omega), if_neg (by omega), if_pos h2]
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (show t - 2 < 36 by omega)])

/-- The rail's west terminus is the last rail index. -/
theorem routeRole_railEnd (width : ℕ) (bLast borrowLast : Bool) :
    routeRole width bLast borrowLast (4 * width + 44) = .railEndTile := by
  rw [routeRole, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]

/-! ## 14. The stop interface for the three repeated roles

The rail, the stem and the seed backbone are the only roles that bond to a copy
of themselves, so they are the only places where a reader could suspect that a
repeated glue "knows" the width. It does not, and this section says exactly what
does stop them.

The mechanism has three parts, and all three are theorems rather than prose:
repetition really is glue-enabled; the terminator is a **different role** with a
face the repeated role does not carry; and where that terminator goes is fixed
by the frame, not by any label. For the stem the frame fact is
`Frame.stemCell_spatialPadding`, which puts the last stem cell at `L.tip`, whose
depth is `span - 1` — a number supplied by the surrounding supertile and not
mentioned by any glue. -/

/-- **The stem repeats, and is stopped by a different role.** Its own inward and
outward faces bond, so the label alone does not terminate the chain; the tip
carries `claimEnter` inward, a face no stem cell has; and the stem carries no
`claimEnter` on any face, so the claim can only follow a tip. Where the tip goes
is `Frame.stemCell_spatialPadding`, a frame fact with no glue in it. -/
theorem stem_stop_interface :
    0 < physics.bond (port .stemTile inw) (port .stemTile outw) ∧
      port .stemTile inw = some .stemStep ∧
      port .tipTile inw = some .claimEnter ∧
      (∀ d : Tile.Geometry.Direction 3, port .stemTile d ≠ some .claimEnter) ∧
      port .tipTile outw = some .stemStep := by
  refine ⟨?_, rfl, rfl, ?_, rfl⟩
  · decide
  · decide

/-- **The rail repeats, and is stopped by a different role.** Same three parts:
the rail's two lane faces bond to each other, the west terminus is the distinct
role `railEndTile` carrying `railExit` downward, and no ordinary rail cell
carries that face — so an arrival descent cannot attach under an interior rail
cell. How many rail cells there are is fixed by the generated list
`EowRoute.eowRail`, whose length is `4 * width + 7`; no label mentions a
width. -/
theorem rail_stop_interface :
    0 < physics.bond (port .railTile west) (port .railTile east) ∧
      port .railEndTile dn = some .railExit ∧
      (∀ d : Tile.Geometry.Direction 3, port .railTile d ≠ some .railExit) ∧
      port (.arrivalPhase 0) up = some .railExit := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · decide
  · decide

/-- **The seed backbone repeats, and is capped at both ends.** Its two lane
faces bond to each other, so the label alone does not terminate the lane. What
terminates it is that neither cap carries the lane label outward: the western
cap has no west face and the eastern cap has no east face. Consequently no
further backbone cell can be appended at either end, whatever the width — the
repeated label never points into vacuum. -/
theorem seedLane_stop_interface :
    0 < physics.bond (port .seedFill west) (port .seedFill east) ∧
      port .seedCapWest west = none ∧ port .seedCapEast east = none ∧
      port .seedCapWest east = some .seedLane ∧
      port .seedCapEast west = some .seedLane := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · decide
  · decide
  · decide

/-! ## 15. Nonconsecutive body contacts are nonbinding

`Classifier.sameColumn_contact_iff` audits which nonconsecutive phases of one
column touch. This section discharges all of them at once, without copying that
clause list and without a second coordinate enumeration: a body face carries
only the seam of the step into or out of its own phase, so two body phases can
share an intra-column seam label only if their indices differ by at most one.

The `Fin` bookkeeping is isolated in `mem_columnSeams`, so that the argument
reads as membership analysis rather than as coercion juggling. -/

/-- **The two seam entries of a body phase, read back.** Any entry of a body
phase's seam row carries a `bodySeam` label with that phase's own history, whose
index is that phase or its predecessor. This is the one place the `Fin 25`
witnesses of `columnSeams` are unpacked. -/
theorem mem_columnSeams {b borrow : Bool} {k : Fin 26}
    {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : (d, g) ∈ columnSeams b borrow k) :
    ∃ j : Fin 25, g = Glue.bodySeam j b borrow ∧
      ((j : ℕ) = (k : ℕ) ∨ (j : ℕ) + 1 = (k : ℕ)) := by
  rw [columnSeams, List.mem_append] at h
  rcases h with h | h
  · split_ifs at h with hk
    · rw [List.mem_singleton, Prod.ext_iff] at h
      exact ⟨⟨(k : ℕ), hk.2⟩, h.2, Or.inl rfl⟩
    · simp at h
  · split_ifs at h with hk
    · rw [List.mem_singleton, Prod.ext_iff] at h
      refine ⟨⟨(k : ℕ) - 1, by have := k.isLt; omega⟩, h.2, Or.inr ?_⟩
      show (k : ℕ) - 1 + 1 = (k : ℕ)
      omega
    · simp at h

/-- **Complete classification of a body face.** Every positive face of a body
phase is one of four things: an intra-column state seam of its own incoming or
outgoing step, the outward end-of-word door of a hub, the borrow a hub reads
west, or the borrow an exit hands east. Read off the wiring table, so it holds
for every phase and every history with no pair enumeration.

The digit recorded on a seam is the phase's own digit except at the hub, which
publishes both digits — one per reader door — precisely because it has not
observed one yet. -/
theorem bodyPort_classification {k : Fin 26} {b borrow : Bool}
    {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port (.bodyPhase k b borrow) d = some g) :
    (∃ (j : Fin 25) (b' : Bool), g = Glue.bodySeam j b' borrow ∧
        ((j : ℕ) = (k : ℕ) ∨ (j : ℕ) + 1 = (k : ℕ)) ∧
        (b' = b ∨ (k : ℕ) = 0)) ∨
      (g = Glue.eowDoor borrow ∧ (k : ℕ) = 0 ∧ d = outw) ∨
      (g = Glue.borrow borrow ∧ (k : ℕ) = 0 ∧ d = west) ∨
      (g = Glue.borrow (outBorrow b borrow) ∧ (k : ℕ) = 25 ∧ d = east) := by
  have hm := port_mem_faceList h
  simp only [faceList, List.append_assoc, List.mem_append] at hm
  rcases hm with h1 | h1 | h1
  · split_ifs at h1 with hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨hd, hg⟩ | ⟨hd, hg⟩ | ⟨hd, hg⟩ | ⟨hd, hg⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hg, hk, hd⟩))
      · exact Or.inr (Or.inl ⟨hg, hk, hd⟩)
      · exact Or.inl ⟨0, false, hg, Or.inl hk.symm, Or.inr hk⟩
      · exact Or.inl ⟨0, true, hg, Or.inl hk.symm, Or.inr hk⟩
    · simp at h1
  · split_ifs at h1 with hk
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      exact Or.inr (Or.inr (Or.inr ⟨h1.2, hk, h1.1⟩))
    · simp at h1
  · obtain ⟨j, hg, hidx⟩ := mem_columnSeams h1
    exact Or.inl ⟨j, b, hg, hidx, Or.inl rfl⟩

/-- **A body face carries only its own seam index.** If a body phase exposes a
`bodySeam` label, that label's index is the phase itself or its predecessor.
Proved from the wiring table, so it holds for every phase and every history
without enumerating pairs. -/
theorem bodySeam_index_of_port {k : Fin 26} {b borrow b' : Bool}
    {d : Tile.Geometry.Direction 3} {j : Fin 25}
    (h : port (.bodyPhase k b borrow) d = some (.bodySeam j b' borrow)) :
    (j : ℕ) = (k : ℕ) ∨ (j : ℕ) + 1 = (k : ℕ) := by
  rcases bodyPort_classification h with ⟨j', b'', hg, hidx, -⟩ | ⟨hg, -, -⟩ |
    ⟨hg, -, -⟩ | ⟨hg, -, -⟩
  · rw [Glue.bodySeam.injEq] at hg
    obtain ⟨hj, -, -⟩ := hg
    subst hj
    exact hidx
  · exact absurd hg (by simp)
  · exact absurd hg (by simp)
  · exact absurd hg (by simp)

/-- **No nonconsecutive pair of body phases shares an intra-column seam.** The
audit obligation for every nonconsecutive same-column contact the accepted
classifier exposes, discharged uniformly.

The three remaining body labels are the two ends of the borrow chain and the
end-of-word door; within one column they sit on phases `25` and `0`, which the
accepted offsets place three lanes apart. -/
theorem body_nonconsecutive_no_shared_seam (b borrow : Bool) (a c : Fin 26)
    (hac : (a : ℕ) + 1 ≠ (c : ℕ)) (hca : (c : ℕ) + 1 ≠ (a : ℕ))
    (hne : (a : ℕ) ≠ (c : ℕ)) (d : Tile.Geometry.Direction 3) (j : Fin 25)
    (b' : Bool)
    (ha : port (.bodyPhase a b borrow) d = some (.bodySeam j b' borrow))
    (hb : port (.bodyPhase c b borrow) d.opposite = some (.bodySeam j b' borrow)) :
    False := by
  rcases bodySeam_index_of_port ha with h1 | h1 <;>
    rcases bodySeam_index_of_port hb with h2 | h2 <;> omega

/-! ## 16. The wiring faces really are the geometric steps

The link that makes seam positivity a statement about the construction rather
than about the table: the face named by `bodyStep` is the direction in which the
accepted geometry actually places the next phase. -/

section StepGeometry

open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence
open Tile.Gadgets.CounterProbe.Classifier
open Tile.Gadgets.CounterProbe.EowRoute
open Tile.Gadgets.CounterProbe.EowContact

/-- The body step table is the geometry, for the column that reads `zero` and
writes `zero`. One of the four bit slices of `bodyStep_geometry`; they are
separate declarations so that no single elaboration exceeds the default budget,
and no option is raised. -/
theorem bodyStep_geometry_ff (i r : ℕ) (k : Fin 25) :
    columnCell i r false false k.succ =
      Tile.Geometry.Position.translate (bodyStep false false k).step
        (columnCell i r false false k.castSucc) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    oriented_sameColumn_iff]
  fin_cases k <;>
    (funext m
     fin_cases m <;>
       simp [phaseOffset, columnOffsets, bodyStep, micro, offsetPoint,
         east_step, west_step, inw_step, outw_step, up_step, dn_step,
         Tile.Geometry.Position.translate, Layout.pt, signOf])

/-- The body step table is the geometry, for the column that reads `zero` and
writes `one`. One of the four bit slices of `bodyStep_geometry`; they are
separate declarations so that no single elaboration exceeds the default budget,
and no option is raised. -/
theorem bodyStep_geometry_ft (i r : ℕ) (k : Fin 25) :
    columnCell i r false true k.succ =
      Tile.Geometry.Position.translate (bodyStep false true k).step
        (columnCell i r false true k.castSucc) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    oriented_sameColumn_iff]
  fin_cases k <;>
    (funext m
     fin_cases m <;>
       simp [phaseOffset, columnOffsets, bodyStep, micro, offsetPoint,
         east_step, west_step, inw_step, outw_step, up_step, dn_step,
         Tile.Geometry.Position.translate, Layout.pt, signOf])

/-- The body step table is the geometry, for the column that reads `one` and
writes `zero`. One of the four bit slices of `bodyStep_geometry`; they are
separate declarations so that no single elaboration exceeds the default budget,
and no option is raised. -/
theorem bodyStep_geometry_tf (i r : ℕ) (k : Fin 25) :
    columnCell i r true false k.succ =
      Tile.Geometry.Position.translate (bodyStep true false k).step
        (columnCell i r true false k.castSucc) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    oriented_sameColumn_iff]
  fin_cases k <;>
    (funext m
     fin_cases m <;>
       simp [phaseOffset, columnOffsets, bodyStep, micro, offsetPoint,
         east_step, west_step, inw_step, outw_step, up_step, dn_step,
         Tile.Geometry.Position.translate, Layout.pt, signOf])

/-- The body step table is the geometry, for the column that reads `one` and
writes `one`. One of the four bit slices of `bodyStep_geometry`; they are
separate declarations so that no single elaboration exceeds the default budget,
and no option is raised. -/
theorem bodyStep_geometry_tt (i r : ℕ) (k : Fin 25) :
    columnCell i r true true k.succ =
      Tile.Geometry.Position.translate (bodyStep true true k).step
        (columnCell i r true true k.castSucc) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    oriented_sameColumn_iff]
  fin_cases k <;>
    (funext m
     fin_cases m <;>
       simp [phaseOffset, columnOffsets, bodyStep, micro, offsetPoint,
         east_step, west_step, inw_step, outw_step, up_step, dn_step,
         Tile.Geometry.Position.translate, Layout.pt, signOf])

/-- **The body step table is the geometry.** Phase `k + 1` of a column is one
`bodyStep bI bO k` step from phase `k`, in the accepted coordinates of
`Incidence.columnOffsets`. Assembled from the four bit slices above. -/
theorem bodyStep_geometry (i r : ℕ) (bI bO : Bool) (k : Fin 25) :
    columnCell i r bI bO k.succ =
      Tile.Geometry.Position.translate (bodyStep bI bO k).step
        (columnCell i r bI bO k.castSucc) := by
  cases bI <;> cases bO
  · exact bodyStep_geometry_ff i r k
  · exact bodyStep_geometry_ft i r k
  · exact bodyStep_geometry_tf i r k
  · exact bodyStep_geometry_tt i r k

/-- **Consecutive seam positivity, with its geometry.** For every column and
every consecutive pair of body phases: the accepted coordinates place phase
`k + 1` one step from phase `k` along the face named by the column's own history,
and the two roles bond across exactly that face.

The column of history `(b, borrow)` is the accepted column that reads `b` and
writes `outBit b borrow`; that identification is the whole content of
`phaseStep`. -/
theorem consecutive_seam_positive (i r : ℕ) (b borrow : Bool) (k : Fin 25) :
    columnCell i r b (outBit b borrow) k.succ =
        Tile.Geometry.Position.translate (phaseStep b borrow k).step
          (columnCell i r b (outBit b borrow) k.castSucc) ∧
      0 < physics.bond (port (bodyRole b borrow k.castSucc) (phaseStep b borrow k))
        (port (bodyRole b borrow k.succ) (phaseStep b borrow k).opposite) :=
  ⟨bodyStep_geometry i r b (outBit b borrow) k, bond_pos_body b borrow k⟩

/-- The end-of-word head step table is the geometry, for the first half of the
head. One of the two index slices of `headStep_geometry`; they are separate
declarations so that no single elaboration exceeds the default budget. -/
theorem headStep_geometry_low (width r : ℕ) (k : Fin 36) (hk : (k : ℕ) < 18) :
    headCell width r ⟨(k : ℕ) + 2, by have := k.isLt; omega⟩ =
      Tile.Geometry.Position.translate (headStep k).step
        (headCell width r ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩) := by
  rw [headCell, headCell, oriented_sameColumn_iff]
  obtain ⟨v, hv⟩ := k
  simp only at hk ⊢
  interval_cases v <;>
    (funext m
     fin_cases m <;>
       simp [headOffset, eowHeadOffsets, headStep, offsetPoint,
         east_step, west_step, inw_step, outw_step, up_step, dn_step,
         Tile.Geometry.Position.translate, Layout.pt])

/-- The head step table is the geometry, for the second half of the head. -/
theorem headStep_geometry_high (width r : ℕ) (k : Fin 36) (hk : 18 ≤ (k : ℕ)) :
    headCell width r ⟨(k : ℕ) + 2, by have := k.isLt; omega⟩ =
      Tile.Geometry.Position.translate (headStep k).step
        (headCell width r ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩) := by
  rw [headCell, headCell, oriented_sameColumn_iff]
  obtain ⟨v, hv⟩ := k
  simp only at hk ⊢
  interval_cases v <;>
    (funext m
     fin_cases m <;>
       simp [headOffset, eowHeadOffsets, headStep, offsetPoint,
         east_step, west_step, up_step, dn_step,
         Tile.Geometry.Position.translate, Layout.pt])

/-- **The head step table is the geometry.** End-of-word route index `k + 2` is
one `headStep k` step from route index `k + 1`, in the accepted coordinates of
`EowRoute.eowHeadOffsets`. -/
theorem headStep_geometry (width r : ℕ) (k : Fin 36) :
    headCell width r ⟨(k : ℕ) + 2, by have := k.isLt; omega⟩ =
      Tile.Geometry.Position.translate (headStep k).step
        (headCell width r ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩) := by
  rcases Nat.lt_or_ge (k : ℕ) 18 with h | h
  · exact headStep_geometry_low width r k h
  · exact headStep_geometry_high width r k h

/-- **Consecutive head-seam positivity, with its geometry.** The accepted
coordinates place head phase `j + 1` — route index `j + 3` — one `headStep`
from head phase `j`, and the two roles bond across exactly that face. -/
theorem consecutive_head_seam_positive (width r : ℕ) (j : Fin 35) (borrow : Bool) :
    headCell width r ⟨(j : ℕ) + 3, by have := j.isLt; omega⟩ =
        Tile.Geometry.Position.translate (headStep j.succ).step
          (headCell width r ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩) ∧
      0 < physics.bond (port (.headPhase j.castSucc borrow) (headStep j.succ))
        (port (.headPhase j.succ borrow) (headStep j.succ).opposite) :=
  ⟨headStep_geometry width r j.succ, bond_pos_head j borrow⟩

/-- **The arrival step table is the geometry.** Arrival phase `m + 1` is one
`arrivalStep m` step from arrival phase `m`, in the accepted coordinates of
`EowRoute.eowTailOffsets`. -/
theorem arrivalStep_geometry (r : ℕ) (m : Fin 5) :
    tailCell r ⟨(m : ℕ) + 1, by have := m.isLt; omega⟩ =
      Tile.Geometry.Position.translate (arrivalStep m).step
        (tailCell r ⟨(m : ℕ), by have := m.isLt; omega⟩) := by
  rw [tailCell, tailCell, oriented_sameColumn_iff]
  obtain ⟨v, hv⟩ := m
  simp only at hv ⊢
  interval_cases v <;>
    (funext j
     fin_cases j <;>
       simp [tailOffset, eowTailOffsets, arrivalStep, offsetPoint,
         east_step, dn_step,
         Tile.Geometry.Position.translate, Layout.pt])

/-- **Consecutive arrival-seam positivity, with its geometry.** -/
theorem consecutive_arrival_seam_positive (r : ℕ) (m : Fin 5) :
    tailCell r ⟨(m : ℕ) + 1, by have := m.isLt; omega⟩ =
        Tile.Geometry.Position.translate (arrivalStep m).step
          (tailCell r ⟨(m : ℕ), by have := m.isLt; omega⟩) ∧
      0 < physics.bond (port (.arrivalPhase m.castSucc) (arrivalStep m))
        (port (.arrivalPhase m.succ) (arrivalStep m).opposite) :=
  ⟨arrivalStep_geometry r m, bond_pos_arrival m⟩

/-- **The exit and the hub of one column never abut.** Their offsets are
`(3,0,0)` and `(0,0,0)`, three lanes apart, so no face of one meets a face of
the other. This is what keeps the borrow chain — the label they share, because
the hub of the *next* column reads what this exit writes — from ever producing
an intra-column bond. -/
theorem exit_hub_not_adjacent (i r : ℕ) (bI bO : Bool) :
    ¬ Tile.Geometry.Adjacent (columnCell i r bI bO 25) (columnCell i r bI bO 0) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    sameColumn_adjacent_iff, offsetAdjacent_iff]
  cases bI <;> cases bO <;>
    simp [OffContact, phaseOffset, columnOffsets, signOf]

/-- The outward and inward directions are distinct.  Together with the three
following opposite-face equations, this rules out a role bonding to itself
through the hub door. -/
theorem outw_ne_inw : outw ≠ inw := by decide

/-- The opposite of the east face is the west face. -/
theorem east_opposite : east.opposite = west := by decide

/-- The opposite of the west face is the east face. -/
theorem west_opposite : west.opposite = east := by decide

/-- The opposite of the outward face is the inward face. -/
theorem outw_opposite : outw.opposite = inw := by decide

/-- The opposite of the inward face is the outward face. -/
theorem inw_opposite : inw.opposite = outw := by decide

/-- **Nonconsecutive body phases never bond, in the accepted geometry.** For two
phases of one column whose indices differ by more than one and whose cells
actually abut, every face pair has zero bond.

All four body labels are discharged: an intra-column state seam cannot be shared
because its index is the phase or its predecessor; the end-of-word door would
have to appear on a face and its own opposite, which is impossible; and the
borrow chain would force the pair to be the exit and the hub of one column,
which `exit_hub_not_adjacent` shows never abut. -/
theorem body_nonconsecutive_nonbinding (i r : ℕ) (b borrow : Bool) (a c : Fin 26)
    (hac : (a : ℕ) + 1 ≠ (c : ℕ)) (hca : (c : ℕ) + 1 ≠ (a : ℕ))
    (hadj : Tile.Geometry.Adjacent (columnCell i r b (outBit b borrow) a)
      (columnCell i r b (outBit b borrow) c)) (d : Tile.Geometry.Direction 3) :
    physics.bond (port (.bodyPhase a b borrow) d)
      (port (.bodyPhase c b borrow) d.opposite) = 0 := by
  have hne : (a : ℕ) ≠ (c : ℕ) := by
    intro hEq
    exact hadj.ne (by rw [Fin.ext hEq])
  by_contra hzero
  obtain ⟨g, hga, hgb⟩ := (bond_pos_iff _ _).mp (Nat.pos_of_ne_zero hzero)
  rcases bodyPort_classification hga with ⟨j, b1, hj, hja, -⟩ | ⟨hj, hk, hd⟩ |
      ⟨hj, hk, hd⟩ | ⟨hj, hk, hd⟩ <;>
    rcases bodyPort_classification hgb with ⟨j', b2, hj', hjb, -⟩ | ⟨hj', hk', hd'⟩ |
      ⟨hj', hk', hd'⟩ | ⟨hj', hk', hd'⟩ <;>
    rw [hj] at hj' <;>
    simp only [reduceCtorEq, Glue.bodySeam.injEq, Glue.borrow.injEq] at hj'
  · obtain ⟨hidx, -, -⟩ := hj'
    subst hidx
    rcases hja with h1 | h1 <;> rcases hjb with h2 | h2 <;> omega
  · subst hd
    rw [outw_opposite] at hd'
    exact outw_ne_inw hd'.symm
  · subst hd
    rw [west_opposite] at hd'
    exact absurd hd' (by decide)
  · subst hd
    rw [west_opposite] at hd'
    obtain rfl : a = 0 := Fin.ext hk
    obtain rfl : c = 25 := Fin.ext hk'
    exact exit_hub_not_adjacent i r b (outBit b borrow) hadj.symm
  · subst hd
    rw [east_opposite] at hd'
    obtain rfl : a = 25 := Fin.ext hk
    obtain rfl : c = 0 := Fin.ext hk'
    exact exit_hub_not_adjacent i r b (outBit b borrow) hadj
  · subst hd
    rw [east_opposite] at hd'
    exact absurd hd' (by decide)

end StepGeometry

end Inventory
end CounterProbe
end Gadgets
end Tile
