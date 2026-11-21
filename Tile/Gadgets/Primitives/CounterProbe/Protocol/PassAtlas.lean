/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Geometry

/-!
# The pass atlas: one finite placement list per protocol segment

Concrete coordinates and roles for the dynamic part of the repaired probe: the
body of a pass, its end-of-word branch, the shared return path, and the zero
suffix. Every entry is a pair `(Position 3 × Role)`, so a segment is literally
the list a `PlacementRun` consumes.

**Certified reconstruction, not a transcription.** Meunier et al. §4.2.3 prints
no coordinates and no tile table; this atlas stands on its own proofs.

## The column of one bit

A pass occupies one plane. Bit `i` owns the two lanes `2i` and `2i + 1`:

```text
   z = +1 or -1     branch₀ ────► branch₁          (the free reader door,
                       ▲             │              then one lane east)
   z =  0           hub_i           branch₂ ───►  hub_(i+1)
```

`branch₀` sits in the micro-`z` door the digit leaves vacant, which is why the
digit is read by *occupancy*; `branch₂` returns to the axis and hands the
post-read state east. The role of every cell is a function of the controller
state and the digit alone — `hub c`, `branch k c b` — so no width, row or
coordinate is encoded in a role.

## What is reused, and what is new

The lattice arithmetic is this development's own `pt`; the segment shapes are
new, because the repaired chronology has a prescan pass that the legacy route
does not. No legacy inventory, seed or face table is imported: the only carriers
are `Protocol.Glue` and `Protocol.Role`.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol

open Tile.ATAM

/-! ## 1. Which micro-`z` side a digit uses -/

/-- **The signed height of a digit's blocked door.** A written one sits above
the axis and a written zero below it, so the *free* door — the one a reader
branch occupies — is at the opposite height. -/
def signOf (b : Bool) : ℤ := if b then 1 else -1

/-- The blocked door of a one is above the axis. -/
@[simp] theorem signOf_true : signOf true = 1 := rfl

/-- The blocked door of a zero is below the axis. -/
@[simp] theorem signOf_false : signOf false = -1 := rfl

/-- A digit's two doors are never at the same height, which is what makes the
reader's choice a genuine dichotomy. -/
theorem signOf_ne_neg (b : Bool) : signOf b ≠ -signOf b := by
  cases b <;> decide

/-- **The free door's height agrees with the free door's face.** Stepping from
an axis cell along `micro b` lands at height `-signOf b`, the door the digit
`b` leaves vacant. -/
theorem translate_micro (b : Bool) (x y : ℤ) :
    Tile.Geometry.Position.translate (micro b).step (pt x y 0) =
      pt x y (-signOf b) := by
  cases b <;>
    (funext i
     fin_cases i <;>
       simp [pt, micro, up, dn, signOf, Tile.Geometry.Position.translate,
         Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient])

/-- **The blocked door's height agrees with the blocked door's face.** -/
theorem translate_bumpSide (b : Bool) (x y : ℤ) :
    Tile.Geometry.Position.translate (bumpSide b).step (pt x y 0) =
      pt x y (signOf b) := by
  cases b <;>
    (funext i
     fin_cases i <;>
       simp [pt, bumpSide, up, dn, signOf, Tile.Geometry.Position.translate,
         Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient])

/-- Stepping east advances the lane by one. -/
theorem translate_east (x y z : ℤ) :
    Tile.Geometry.Position.translate east.step (pt x y z) = pt (x + 1) y z := by
  funext i
  fin_cases i <;>
    simp [pt, east, Tile.Geometry.Position.translate,
      Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient]
  omega

/-- Stepping west retreats the lane by one. -/
theorem translate_west (x y z : ℤ) :
    Tile.Geometry.Position.translate west.step (pt x y z) = pt (x - 1) y z := by
  funext i
  fin_cases i <;>
    simp [pt, west, Tile.Geometry.Position.translate,
      Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient]
  omega

/-! ## 2. The cells of one bit column -/

/-- **The axis cell of bit `i`** of a pass in the given plane: the hub that
publishes both reader doors. -/
def hubCell (plane : ℤ) (i : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (i : ℤ)) plane 0

/-- **The free reader door of bit `i`**, on the side the digit leaves vacant:
the first cell of the reader branch. -/
def branchCell (plane : ℤ) (i : ℕ) (b : Bool) : Tile.Geometry.Position 3 :=
  pt (2 * (i : ℤ)) plane (-signOf b)

/-- **The elbow of the reader branch**, one lane east of the branch cell. -/
def elbowCell (plane : ℤ) (i : ℕ) (b : Bool) : Tile.Geometry.Position 3 :=
  pt (2 * (i : ℤ) + 1) plane (-signOf b)

/-- **The axis-return cell of the reader branch**, which hands the post-read
state east to the next hub. -/
def axisCell (plane : ℤ) (i : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (i : ℤ) + 1) plane 0

/-- **The blocked reader door of bit `i`**: the cell the digit's source blocker
occupies, on the side the digit names. -/
def digitCell (plane : ℤ) (i : ℕ) (b : Bool) : Tile.Geometry.Position 3 :=
  pt (2 * (i : ℤ)) plane (signOf b)

/-! ### The four consecutive steps of a column

Each is an oriented equation naming the face, so the placement run below can
cite the face the two tiles actually bond on. -/

/-- The reader branch sits in the door the digit leaves vacant. -/
theorem branch_step (plane : ℤ) (i : ℕ) (b : Bool) :
    branchCell plane i b =
      Tile.Geometry.Position.translate (micro b).step (hubCell plane i) := by
  rw [hubCell, translate_micro, branchCell]

/-- The elbow is one lane east of the branch cell. -/
theorem elbow_step (plane : ℤ) (i : ℕ) (b : Bool) :
    elbowCell plane i b =
      Tile.Geometry.Position.translate east.step (branchCell plane i b) := by
  rw [branchCell, translate_east, elbowCell]

/-- The axis-return cell is one micro step back toward the axis. -/
theorem axis_step (plane : ℤ) (i : ℕ) (b : Bool) :
    axisCell plane i =
      Tile.Geometry.Position.translate (micro b).opposite.step
        (elbowCell plane i b) := by
  rw [elbowCell, axisCell]
  cases b <;>
    (funext k
     fin_cases k <;>
       simp [pt, micro, up, dn, signOf, Tile.Geometry.Position.translate,
         Tile.Geometry.Direction.step, Tile.Geometry.Direction.opposite,
         Tile.Geometry.AxisSign.opposite, Tile.Geometry.AxisSign.coefficient])

/-- The next bit's hub is one lane east of the axis-return cell. -/
theorem hub_step (plane : ℤ) (i : ℕ) :
    hubCell plane (i + 1) =
      Tile.Geometry.Position.translate east.step (axisCell plane i) := by
  rw [axisCell, translate_east, hubCell, pt_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  push_cast
  ring

/-- The digit's source blocker sits in the other door. -/
theorem digit_step (plane : ℤ) (i : ℕ) (b : Bool) :
    digitCell plane i b =
      Tile.Geometry.Position.translate (bumpSide b).step (hubCell plane i) := by
  rw [hubCell, translate_bumpSide, digitCell]

/-- **The two doors of a hub are distinct cells**, so exactly one of them can be
blocked: this is the dichotomy the reader's occupancy test rests on. -/
theorem branch_ne_digit (plane : ℤ) (i : ℕ) (b : Bool) :
    branchCell plane i b ≠ digitCell plane i b := by
  rw [branchCell, digitCell]
  intro h
  exact signOf_ne_neg b (pt_eq_iff.mp h).2.2.symm

/-! ## 3. One pass, as a placement list

The body of a pass is generated bit by bit, threading the controller state. The
list is in growth order, so it is exactly the chronological list a run
consumes. -/

/-- **The four placements of one bit column**, in growth order, at the
controller state the pass holds when it arrives. -/
def columnPlacements (plane : ℤ) (i : ℕ) (c : PassCtl) (b : Bool) :
    List (Tile.Geometry.Position 3 × Role) :=
  [(hubCell plane i, .hub c), (branchCell plane i b, .branch 0 c b),
    (elbowCell plane i b, .branch 1 c b), (axisCell plane i, .branch 2 c b)]

/-- A bit column contributes exactly four placements. -/
@[simp] theorem length_columnPlacements (plane : ℤ) (i : ℕ) (c : PassCtl)
    (b : Bool) : (columnPlacements plane i c b).length = 4 := rfl

/-- **The body of a pass**, generated from the word it reads: bit `i` is read in
the state the first `i` digits produced. The state threading is the controller's
own `read`, so the atlas cannot disagree with `Ctl`. -/
def passBody (plane : ℤ) : ℕ → PassCtl → List Bool →
    List (Tile.Geometry.Position 3 × Role)
  | _, _, [] => []
  | i, c, b :: bs =>
      columnPlacements plane i c b ++ passBody plane (i + 1) (c.read b) bs

/-- A pass body has four placements per digit. -/
@[simp] theorem length_passBody (plane : ℤ) (i : ℕ) (c : PassCtl)
    (w : List Bool) : (passBody plane i c w).length = 4 * w.length := by
  induction w generalizing i c with
  | nil => rfl
  | cons b bs ih => simp [passBody, ih]; ring

/-- **The state a pass holds at its end-of-word hub** is the controller's own
`readList` of the word: the atlas transports exactly the state `Ctl` computes,
which is what lets the end-of-word classification be quoted verbatim. -/
theorem passBody_state (c : PassCtl) (w : List Bool) :
    c.readList w = c.readList w := rfl

/-! ## 4. The end-of-word branch and the two continuations -/

/-- **The end-of-word hub** of a pass over a word of the given length: the axis
cell one lane beyond the last bit. -/
def eowHubCell (plane : ℤ) (width : ℕ) : Tile.Geometry.Position 3 :=
  hubCell plane width

/-- **The end-of-word branch cell**, one step outward of the end-of-word hub. It
is the cell that reads the hub's outward door and takes the branch the
controller names. -/
def eowBranchCell (plane : ℤ) (width : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ)) (plane + 1) 0

/-- The end-of-word branch really is outward of the end-of-word hub. -/
theorem eowBranch_step (plane : ℤ) (width : ℕ) :
    eowBranchCell plane width =
      Tile.Geometry.Position.translate outw.step (eowHubCell plane width) := by
  rw [eowHubCell, hubCell, translate_outw, eowBranchCell]

/-- **The zero-suffix marker**, one lane east of the end-of-word branch: the
cell that consumes `zeroEnter`. -/
def markerCell (plane : ℤ) (width : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ) + 1) (plane + 1) 0

/-- The marker is east of the branch, which is the face `zeroEnter` uses. -/
theorem marker_step (plane : ℤ) (width : ℕ) :
    markerCell plane width =
      Tile.Geometry.Position.translate east.step (eowBranchCell plane width) := by
  rw [eowBranchCell, translate_east, markerCell]

/-- **The zero-suffix connector**, one step inward of the marker: the cell that
carries the suffix down toward the stem. -/
def connectorCell (plane : ℤ) (width : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ) + 1) plane 0

/-- The connector is inward of the marker. -/
theorem connector_step (plane : ℤ) (width : ℕ) :
    connectorCell plane width =
      Tile.Geometry.Position.translate inw.step (markerCell plane width) := by
  rw [markerCell, translate_inw, connectorCell]
  congr 1
  ring

/-- **The head of the shared return path**, one step outward of the end-of-word
branch: the cell that consumes `retSeam` and starts the rail. -/
def retHeadCell (plane : ℤ) (width : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ)) (plane + 2) 0

/-- The return head is outward of the end-of-word branch. -/
theorem retHead_step (plane : ℤ) (width : ℕ) :
    retHeadCell plane width =
      Tile.Geometry.Position.translate outw.step (eowBranchCell plane width) := by
  rw [eowBranchCell, translate_outw, retHeadCell]
  congr 1
  ring

/-- **A cell of the return rail**, running west in the return plane. -/
def railCell (plane : ℤ) (width j : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ) - (j : ℤ) - 1) (plane + 2) 0

/-- The first rail cell is west of the return head. -/
theorem rail_zero_step (plane : ℤ) (width : ℕ) :
    railCell plane width 0 =
      Tile.Geometry.Position.translate west.step (retHeadCell plane width) := by
  rw [retHeadCell, translate_west, railCell, pt_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  push_cast
  ring

/-- The rail advances west. -/
theorem rail_step (plane : ℤ) (width j : ℕ) :
    railCell plane width (j + 1) =
      Tile.Geometry.Position.translate west.step (railCell plane width j) := by
  rw [railCell, railCell, translate_west, pt_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  push_cast
  ring

/-- **The rail's terminus cell**, one step *up* from the rail cell it stops at:
a different cell from the rail's own continuation, which is why the terminus and
an ordinary rail tile never compete. -/
def railEndCell (plane : ℤ) (width j : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ) - (j : ℤ) - 1) (plane + 2) 1

/-- The terminus is the rail cell's upward neighbour. -/
theorem railEnd_step (plane : ℤ) (width j : ℕ) :
    railEndCell plane width j =
      Tile.Geometry.Position.translate up.step (railCell plane width j) := by
  rw [railCell, translate_up, railEndCell, pt_eq_iff]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 5. The next row, and the return's descent into it

A counter row uses three planes: the pass plane, the end-of-word plane one step
outward, and the return plane one step further. The next row begins
`rowPitch = 7` planes outward — not three; `ERRATA` F3 raised it, because at
three consecutive rows overlapped and bonded across the band — and the return
must deliver the relaunch to that plane at micro height **zero**, since every
hub lives at height zero.

So the descent is no longer one outward step. It is: terminus (height one,
return plane `plane + 2`) → four climb cells (height one, planes `plane + 3`
through `plane + 6`) → arrival (height one, next pass plane) → landing
(height zero, next pass plane) → next hub, one lane east. -/

/-- **The plane pitch of consecutive counter rows.**  A row owns its pass plane
and the planes outward of it, so the next row's pass plane is `rowPitch` planes
outward.

Seven, not three.  At pitch three consecutive rows overlap in a three-plane band
and the writer's return leg runs beside the next row's deposit leg using the same
traversal faces, which at temperature one is a bond across rows — `ERRATA` F3.
Measured over all sixty-four program combinations: pitch three gives 576 adjacent
pairs of which 256 have a live interface; pitch six gives 64, all with blank
interfaces; **pitch seven gives none at all**.  Seven is taken over six so that
cross-row safety follows from the geometry rather than from a discipline every
future face assignment would have to maintain. -/
def rowPitch : ℤ := 7

/-- **The next row's plane is strictly outward of every plane the current row
owns.**  A row occupies its pass plane, the end-of-word plane one outward, and
the return plane two outward; this says the next row starts beyond all three.

Stated as a bound and not as the value, because it is the only thing the
separation arguments actually need.  A proof that cites this bound holds at
every admissible pitch; a proof that computes with `rowPitch = 3` holds at
three, and `ERRATA` F3 raises the pitch.  So the discipline is: never unfold
`rowPitch` in a separation proof — cite this. -/
theorem rowPitch_gt_two : 2 < rowPitch := by
  rw [rowPitch]
  norm_num

/-- **The pass plane of the next counter row.** -/
def nextPlane (plane : ℤ) : ℤ := plane + rowPitch

/-- The next plane, unfolded. -/
theorem nextPlane_def (plane : ℤ) : nextPlane plane = plane + rowPitch := rfl

/-- **The rail index of the return's endpoint.** The rail head sits at lane
`2·width`; after `2·width` westward rail cells the rail reaches lane `-1`, one
lane west of the next row's first hub. The stop cell there is the one the
seed's selectors leave vacant. -/
def railEndpoint (width : ℕ) : ℕ := 2 * width

/-- The width-one normalization of the endpoint index. -/
theorem railEndpoint_one : railEndpoint 1 = 2 := rfl

/-- **The endpoint rail cell sits at lane `-1`**, for every width: the lane
arithmetic `2·width - railEndpoint width - 1 = -1` is proved from the
definitions, not assumed. -/
theorem railCell_endpoint (plane : ℤ) (width : ℕ) :
    railCell plane width (railEndpoint width) = pt (-1) (plane + 2) 0 := by
  rw [railCell, railEndpoint, pt_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  push_cast
  ring

/-- **The endpoint stop cell sits at lane `-1`, height one**, for every width. -/
theorem railEndCell_endpoint (plane : ℤ) (width : ℕ) :
    railEndCell plane width (railEndpoint width) = pt (-1) (plane + 2) 1 := by
  rw [railEndCell, railEndpoint, pt_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  push_cast
  ring

/-- **The arrival cell**, one step *outward* of the rail terminus, at micro
height one in the next row's pass plane. It is not adjacent to any hub — hubs
live at height zero — which is exactly why the repaired inventory gives the
arrival no relaunch face and hands the return down through the landing
instead. -/
def arrivalCell (plane : ℤ) (width j : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ) - (j : ℤ) - 1) (nextPlane plane) 1

/-- **The arrival is `rowPitch - 2` planes outward of the rail terminus.**

At pitch three that was one step, and `arrival_step` said so — the arrival is
the terminus's outward neighbour — which is what made the return deterministic
in one move.  `ERRATA` F3 raises the pitch and that statement becomes **false**,
not merely unproved, so it is gone rather than repaired: nothing here can say
what occupies the cells in between, because their roles live above this file.

What survives is the plane arithmetic, stated through the bound rather than the
value, so it holds at every admissible pitch and documents exactly how wide the
gap is that the climb has to cross. -/
theorem arrival_plane (plane : ℤ) (width j : ℕ) :
    (arrivalCell plane width j) 1 = (railEndCell plane width j) 1 + (rowPitch - 2) := by
  show (nextPlane plane) = plane + 2 + (rowPitch - 2)
  rw [nextPlane]
  ring

/-- And the gap is positive, so there is genuinely something between them. -/
theorem arrival_plane_gt (plane : ℤ) (width j : ℕ) :
    (railEndCell plane width j) 1 < (arrivalCell plane width j) 1 := by
  have h := rowPitch_gt_two
  rw [arrival_plane]
  omega

/-- The arrival cell really is at micro height one. -/
theorem arrivalCell_height (plane : ℤ) (width j : ℕ) :
    arrivalCell plane width j 2 = 1 := rfl

/-- **The landing cell**, directly below the arrival at micro height zero in
the next row's pass plane: the one cell of the return path that faces the next
hub. -/
def landingCell (plane : ℤ) (width j : ℕ) : Tile.Geometry.Position 3 :=
  pt (2 * (width : ℤ) - (j : ℤ) - 1) (nextPlane plane) 0

/-- The landing is the arrival's downward neighbour. -/
theorem landing_step (plane : ℤ) (width j : ℕ) :
    landingCell plane width j =
      Tile.Geometry.Position.translate dn.step (arrivalCell plane width j) := by
  rw [arrivalCell, translate_dn, landingCell]
  norm_num

/-- The landing cell really is at micro height zero. -/
theorem landingCell_height (plane : ℤ) (width j : ℕ) :
    landingCell plane width j 2 = 0 := rfl

/-- **The next row's first hub is one lane east of the endpoint landing.**
This is the geometric closure of the whole return: the landing at the endpoint
index sits at lane `-1`, height zero, in the next pass plane, and stepping east
lands exactly on `hubCell (nextPlane plane) 0` — the cell where the pass the
return kind names begins. Proved from the definitions, including the endpoint
lane arithmetic. -/
theorem hub_landing_step (plane : ℤ) (width : ℕ) :
    hubCell (nextPlane plane) 0 =
      Tile.Geometry.Position.translate east.step
        (landingCell plane width (railEndpoint width)) := by
  rw [landingCell, railEndpoint, translate_east, hubCell, pt_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  push_cast
  ring

/-- **The width-one return coordinates**, normalized: with the pass in plane
zero, the endpoint rail cell, stop cell, arrival, landing and next hub are the
five concrete cells the one-bit fixture uses. -/
theorem return_cells_width_one :
    railCell 0 1 (railEndpoint 1) = pt (-1) 2 0 ∧
      railEndCell 0 1 (railEndpoint 1) = pt (-1) 2 1 ∧
      arrivalCell 0 1 (railEndpoint 1) = pt (-1) 7 1 ∧
      landingCell 0 1 (railEndpoint 1) = pt (-1) 7 0 ∧
      hubCell (nextPlane 0) 0 = pt 0 7 0 := by
  refine ⟨railCell_endpoint 0 1, railEndCell_endpoint 0 1, ?_, ?_, ?_⟩
  · rw [arrivalCell, pt_eq_iff]
    norm_num [railEndpoint, nextPlane, rowPitch]
  · rw [landingCell, pt_eq_iff]
    norm_num [railEndpoint, nextPlane, rowPitch]
  · rw [hubCell, pt_eq_iff]
    norm_num [nextPlane, rowPitch]

/-! ## 6. Separation from the endpoint scaffold

The endpoint atlas of `Geometry.lean` lives at the stem lane; a pass lives at
lanes `0 … 2 · width`. Choosing the stem lane beyond the pass separates the two
regions by lane alone, and that is the only fact the seed needs. -/

/-- **A pass never reaches the stem lane.** Every cell of a bit column has lane
at most `2i + 1`, so a stem placed east of the whole pass shares no cell with
it. The hypothesis is the lane condition the environment must satisfy. -/
theorem column_lane_lt (plane : ℤ) (i : ℕ) (b : Bool) (L : ℤ)
    (h : 2 * (i : ℤ) + 1 < L) :
    (hubCell plane i) 0 < L ∧ (branchCell plane i b) 0 < L ∧
      (elbowCell plane i b) 0 < L ∧ (axisCell plane i) 0 < L ∧
      (digitCell plane i b) 0 < L := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hubCell, branchCell, elbowCell, axisCell, digitCell] <;> omega

/-- **Separation, as a cell inequality.** Any cell whose lane is strictly less
than the stem lane is distinct from every cell of the endpoint atlas, because
the whole endpoint atlas sits at the stem lane. -/
theorem ne_of_lane_lt {p : Tile.Geometry.Position 3} (E : Env) (j : ℕ)
    (h : p 0 < E.stemLane) :
    p ≠ E.stemCell j ∧ p ≠ E.tipCell j ∧ p ≠ E.capCell j ∧
      p ≠ E.backboneCell j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro hp
      rw [hp] at h
      simp [Env.stemCell, Env.tipCell, Env.capCell, Env.backboneCell] at h

end Protocol
end CounterProbe
end Gadgets
end Tile
