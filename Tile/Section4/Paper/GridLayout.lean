/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.Index
public import Tile.Blocks.Embedding
public import Tile.Geometry.QuarterTurn
public import Tile.Section4.Paper.TileSetEncoder

@[expose] public section


/-!
# The C7 platform grid layout

Pure coordinate geometry of one supertile of the Section 4 platform, as a
function of the target tile count `n`.  No tiles, no glues, no dynamics: this
file fixes *where* every declared cell of a macroblock sits, and proves the
five geometric facts the rest of the platform consumes.

## Side frames

A macroblock is `side n × side n × 6` cells.  Every declared cell is named by
a compass side `s : Side4` together with a pair `(u, v)` where `u` runs
*along* the side and `v` measures depth *inward* from that side's edge.  The
north side is canonical (`u` is the block's `x`, depth is measured down from
`y = side n - 1`) and the other three frames are the images of the north one
under the repo's quarter turns (`Tile.Geometry.QuarterTurn.rotatePosition`,
conjugated by the translation that maps the block box to itself).  This is
`frame_rot`, and it is what `rotation_coherent` exports: one gadget proof,
drawn east-west, serves all four sides.

Because the four frames are quarter-turn images of one another, the entry
index runs **clockwise** around the block boundary: entries increase west to
east on the north side, north to south on the east side, east to west on the
south side, and south to north on the west side.  Equivalently, entry `j` of
side `s` is at distance `cp * j + gap n` from the corner that comes *first*
clockwise along `s`.  Fixing this convention is what makes the seam equation
`neighbour_superside` exact on all four sides with the *same* index `j`.

## Rows

Along a side, the declared cells sit on rows of constant depth `v`, ordered
outward-to-inward:

| depth `v`     | family                | what it is                          |
|---------------|-----------------------|-------------------------------------|
| `0`           | `sCell`               | the input superside word             |
| `3`           | `outRowCell`          | the output row (writes one pitch out)|
| `8`           | `encCell`             | the resident copy of `enc T`         |
| `12`          | `sMarkCell`           | the mark bits, lifted inward         |
| `16`          | `markerCell`          | the selection row's per-entry marker |
| `20`          | `selRowCell`          | the selection row itself             |
| `24 + 4 * i`  | `sIdCell _ i`         | the identified id bits, for the decoder |

Depths `0` and `3` are one row pitch apart in the sense that matters: the
output row at depth `3` writes at depth `-1`, which *is* depth `0` of the
opposite side of the neighbouring block.  That single arithmetic fact is
`neighbour_superside`, the H3 seam.

The id-bit rows are innermost on purpose: `sIdCell` carries the id of the tile
the *selection* row identified, so it is produced after the selection row, and
the trace decoder reads it there.

## The two constants

`margin n = idW n + 7` columns and `corner = 1`.  These are the smallest
choices compatible with three requirements, all of which are proved below:

* the strip must be *centred* in the block, so that the mirror `u ↦ side n -
  1 - u` carries slot `i` to slot `entriesPerSide n - 1 - i` exactly
  (`slotU_mirror`) — this is what makes the seam exact rather than
  approximate;
* the corner gap `gap n` must exceed the deepest declared row `vmax n`, or two
  adjacent sides' families would collide at a corner (`frame_side`);
* `side n` must be odd, so the block has an integer centre cell fixed by all
  four quarter turns (`mid_eq`).

The gap is `4 * idW n + 32`, which is *not* a constant: it has to dominate the
strip depth, and the strip is `idW n` id-bit rows deep.  `corner = 1` is the
parity correction that makes `side n` odd.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Paper
namespace GridLayout

open Tile.Geometry
open Tile.Section4.Paper.TileSetEncoder (Side4)

/-! ## 0. Lattice points -/

/-- A three-dimensional lattice point from its coordinates. -/
def pt (x y z : ℤ) : Position 3 :=
  fun i => if (i : ℕ) = 0 then x else if (i : ℕ) = 1 then y else z

@[simp]
theorem pt_apply_zero (x y z : ℤ) : pt x y z 0 = x := rfl

@[simp]
theorem pt_apply_one (x y z : ℤ) : pt x y z 1 = y := rfl

@[simp]
theorem pt_apply_two (x y z : ℤ) : pt x y z 2 = z := rfl

/-- Three coordinates determine a point of the three-dimensional lattice. -/
theorem pos_ext {p q : Position 3}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Equality of explicit lattice points is equality of coordinates. -/
theorem pt_eq_iff {a b c a' b' c' : ℤ} :
    pt a b c = pt a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp]
theorem vec3_apply_zero (a b c : ℤ) : (![a, b, c] : Position 3) 0 = a := rfl

@[simp]
theorem vec3_apply_one (a b c : ℤ) : (![a, b, c] : Position 3) 1 = b := rfl

@[simp]
theorem vec3_apply_two (a b c : ℤ) : (![a, b, c] : Position 3) 2 = c := rfl

/-- A two-dimensional lattice point from its coordinates. -/
def pt2 (x y : ℤ) : Position 2 :=
  fun i => if (i : ℕ) = 0 then x else y

@[simp]
theorem pt2_apply_zero (x y : ℤ) : pt2 x y 0 = x := rfl

@[simp]
theorem pt2_apply_one (x y : ℤ) : pt2 x y 1 = y := rfl

/-! ## 1. Constants of the layout -/

/-- Column pitch of the transducer rows (`TransducerBit.colPitch`). -/
def cp : ℤ := 8

/-- Row pitch of the transducer rows (`TransducerBit.rowPitch`). -/
def rp : ℤ := 4

variable (n : ℕ)

/-- Width of a tile-type number, as in `TileSetEncoder.idWidth`. -/
def idW : ℕ := Nat.size n

/-- Entries of one `enc T` record: the id bits and the four side strings. -/
def encFields : ℕ := idW n + 4 * n

/-- Entries along one input superside: the `S` list plus one `enc T` copy. -/
def entriesPerSide : ℕ := n + n * encFields n

/-- Extra columns per side, for the corner gap and the row-end turns. -/
def margin : ℕ := idW n + 7

/-- The parity correction that makes the supertile odd-sided. -/
def corner : ℕ := 1

/-- Columns of one side of a supertile. -/
def sideCols : ℕ := entriesPerSide n + margin n

/-- The supertile edge length, as a natural number. -/
def scaleNat : ℕ := 8 * sideCols n + corner

/-- The supertile edge length is positive. -/
theorem scaleNat_pos : 0 < scaleNat n := by
  simp only [scaleNat, corner]
  omega

/-- The supertile scale, as the positive natural the block machinery wants. -/
def scale : ℕ+ := ⟨scaleNat n, scaleNat_pos n⟩

/-- The supertile edge length, as an integer. -/
def side : ℤ := (scaleNat n : ℤ)

/-- `Blocks.scaleInt` of the layout scale is the edge length. -/
@[simp]
theorem scaleInt_scale : Blocks.scaleInt (scale n) = side n := rfl

/-- The corner gap: the number of columns at each end of a side that carry no
declared cell.  It has to exceed `vmax n`. -/
def gap : ℤ := 4 * (idW n : ℤ) + 32

/-- The deepest declared row of the strip. -/
def vmax : ℤ := 4 * (idW n : ℤ) + 20

/-- The depth at which a side's probe pyramid starts, just inside the strip. -/
def depth : ℤ := 4 * (idW n : ℤ) + 24

/-- Half of `side n - 1`: the block has an integer centre. -/
def mid : ℤ := 4 * (sideCols n : ℤ)

/-- The block is odd-sided, with `mid n` its exact centre. -/
theorem mid_eq : 2 * mid n + 1 = side n := by
  simp only [mid, side, scaleNat, corner]
  push_cast
  ring

theorem side_eq :
    side n = 8 * (entriesPerSide n : ℤ) + 8 * (idW n : ℤ) + 57 := by
  simp only [side, scaleNat, sideCols, margin, corner]
  push_cast
  ring

theorem vmax_lt_gap : vmax n < gap n := by
  simp only [vmax, gap]
  omega

theorem vmax_nonneg : 0 ≤ vmax n := by
  simp only [vmax]
  positivity

theorem two_vmax_lt : 2 * vmax n < side n - 1 := by
  rw [side_eq]
  simp only [vmax]
  omega

theorem vmax_lt_side : vmax n ≤ side n - 1 := by
  have := two_vmax_lt n
  have := vmax_nonneg n
  omega

theorem depth_lt_mid : depth n < mid n := by
  simp only [depth, mid, sideCols, margin]
  push_cast
  omega

theorem depth_nonneg : 0 ≤ depth n := by
  simp only [depth]
  positivity

/-- The column of slot `i` along a side. -/
def slotU (i : ℤ) : ℤ := cp * i + gap n

/-- **The strip is centred.**  Reflecting a side reverses the slot order
exactly; there is no off-by-one.  This is the arithmetic that makes the H3
seam an equation rather than an approximation. -/
theorem slotU_mirror (i : ℤ) :
    side n - 1 - slotU n ((entriesPerSide n : ℤ) - 1 - i) = slotU n i := by
  rw [side_eq]
  simp only [slotU, cp, gap]
  ring

theorem slotU_lower {i : ℤ} (h : 0 ≤ i) : gap n ≤ slotU n i := by
  simp only [slotU, cp]
  omega

theorem slotU_upper {i : ℤ} (h : i ≤ (entriesPerSide n : ℤ) - 1) :
    slotU n i ≤ side n - 1 - gap n := by
  rw [side_eq]
  simp only [slotU, cp, gap]
  omega

/-! ## 2. Side frames -/

/-- The plane of the strip: the base plane of the output layer `L2`. -/
def zStrip : ℤ := 4

/-- The plane of the vertical bridges: the base plane of `L1`. -/
def zBridge : ℤ := 2

/-- The plane of the probes and of the centre: the base plane of `L0`. -/
def zProbe : ℤ := 0

/-- Side `s`'s local frame: `u` runs along the side, `v` measures depth
inward from that side's edge.  The north frame is canonical. -/
def frame : Side4 → ℤ → ℤ → ℤ → Position 3
  | .N, u, v, z => pt u (side n - 1 - v) z
  | .E, u, v, z => pt (side n - 1 - v) (side n - 1 - u) z
  | .S, u, v, z => pt (side n - 1 - u) v z
  | .W, u, v, z => pt v u z

/-- The along-side coordinate of a lattice point in side `s`'s frame. -/
def frameU : Side4 → Position 3 → ℤ
  | .N, p => p 0
  | .E, p => side n - 1 - p 1
  | .S, p => side n - 1 - p 0
  | .W, p => p 1

/-- The inward depth of a lattice point in side `s`'s frame. -/
def frameV : Side4 → Position 3 → ℤ
  | .N, p => side n - 1 - p 1
  | .E, p => side n - 1 - p 0
  | .S, p => p 1
  | .W, p => p 0

@[simp]
theorem frameU_frame (s : Side4) (u v z : ℤ) :
    frameU n s (frame n s u v z) = u := by
  cases s <;> simp only [frame, frameU, pt_apply_zero, pt_apply_one] <;> ring

@[simp]
theorem frameV_frame (s : Side4) (u v z : ℤ) :
    frameV n s (frame n s u v z) = v := by
  cases s <;> simp only [frame, frameV, pt_apply_zero, pt_apply_one] <;> ring

@[simp]
theorem frame_apply_two (s : Side4) (u v z : ℤ) :
    frame n s u v z 2 = z := by
  cases s <;> rfl

/-- A frame is injective in its three arguments. -/
theorem frame_inj {s : Side4} {u v z u' v' z' : ℤ}
    (h : frame n s u v z = frame n s u' v' z') :
    u = u' ∧ v = v' ∧ z = z' := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (frameU n s) h
    rwa [frameU_frame, frameU_frame] at h0
  · have h1 := congrArg (frameV n s) h
    rwa [frameV_frame, frameV_frame] at h1
  · have h2 := congrFun h 2
    rwa [frame_apply_two, frame_apply_two] at h2

/-- **The corner gap works.**  A cell of the declared strip determines the
side it belongs to: two different sides' strips never meet, because the depth
of a declared row is smaller than the gap left at each end of a side. -/
theorem frame_side {s t : Side4} {u v z u' v' z' : ℤ}
    (h : frame n s u v z = frame n t u' v' z')
    (hu : gap n ≤ u) (_hu' : u ≤ side n - 1 - gap n)
    (_hv : 0 ≤ v) (hv' : v ≤ vmax n)
    (hw : gap n ≤ u') (hw' : u' ≤ side n - 1 - gap n)
    (_hx : 0 ≤ v') (hx' : v' ≤ vmax n) : s = t := by
  have hgv := vmax_lt_gap n
  have h2v := two_vmax_lt n
  cases s <;> cases t <;>
    simp only [frame, pt_eq_iff] at h <;>
    obtain ⟨h1, h2, h3⟩ := h <;>
    first
      | rfl
      | omega

/-! ## 3. Quarter turns and the four side frames -/

/-- The quarter turn carrying the canonical north frame to side `s`. -/
def turnOf : Side4 → QuarterTurn
  | .N => .zero
  | .W => .one
  | .S => .two
  | .E => .three

/-- The translation that turns a rotation about the lattice origin into a
rotation of the block box onto itself. -/
def rotShift : QuarterTurn → Position 3
  | .zero => pt 0 0 0
  | .one => pt (side n - 1) 0 0
  | .two => pt (side n - 1) (side n - 1) 0
  | .three => pt 0 (side n - 1) 0

/-- The repo's quarter turn of lattice positions, recentred on the block. -/
def rotLocal (q : QuarterTurn) (p : Position 3) : Position 3 :=
  Position.translate (rotShift n q) (QuarterTurn.rotatePosition q p)

theorem rotLocal_zero (p : Position 3) :
    rotLocal n .zero p = pt (p 0) (p 1) (p 2) := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp only [rotLocal, rotShift, QuarterTurn.rotatePosition_zero,
      Position.translate_apply, pt_apply_zero, pt_apply_one, pt_apply_two] <;>
    ring

theorem rotLocal_one (p : Position 3) :
    rotLocal n .one p = pt (side n - 1 - p 1) (p 0) (p 2) := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp only [rotLocal, rotShift, QuarterTurn.rotatePosition,
      Position.translate_apply, pt_apply_zero, pt_apply_one, pt_apply_two,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
    ring

theorem rotLocal_two (p : Position 3) :
    rotLocal n .two p = pt (side n - 1 - p 0) (side n - 1 - p 1) (p 2) := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp only [rotLocal, rotShift, QuarterTurn.rotatePosition,
      Position.translate_apply, pt_apply_zero, pt_apply_one, pt_apply_two,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
    ring

theorem rotLocal_three (p : Position 3) :
    rotLocal n .three p = pt (p 1) (side n - 1 - p 0) (p 2) := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp only [rotLocal, rotShift, QuarterTurn.rotatePosition,
      Position.translate_apply, pt_apply_zero, pt_apply_one, pt_apply_two,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;>
    ring

/-- **The four frames are one frame, rotated.**  Every side's frame is the
image of the canonical north frame under the repo's quarter turn
`QuarterTurn.rotatePosition`, so a gadget drawn once east-west transports to
all four sides. -/
theorem frame_rot (s : Side4) (u v z : ℤ) :
    frame n s u v z = rotLocal n (turnOf s) (frame n .N u v z) := by
  cases s <;>
    simp only [turnOf, frame, rotLocal_zero, rotLocal_one, rotLocal_two,
      rotLocal_three, pt_apply_zero, pt_apply_one, pt_apply_two] <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [pt_apply_zero, pt_apply_one, pt_apply_two] <;>
    first
      | rfl
      | ring

theorem frameU_rot (s : Side4) (p : Position 3) :
    frameU n s (rotLocal n (turnOf s) p) = frameU n .N p := by
  cases s <;>
    simp only [turnOf, frameU, rotLocal_zero, rotLocal_one, rotLocal_two,
      rotLocal_three, pt_apply_zero, pt_apply_one] <;>
    first
      | rfl
      | ring

theorem frameV_rot (s : Side4) (p : Position 3) :
    frameV n s (rotLocal n (turnOf s) p) = frameV n .N p := by
  cases s <;>
    simp only [turnOf, frameV, rotLocal_zero, rotLocal_one, rotLocal_two,
      rotLocal_three, pt_apply_zero, pt_apply_one]

theorem rotLocal_apply_two (s : Side4) (p : Position 3) :
    rotLocal n (turnOf s) p 2 = p 2 := by
  cases s <;>
    simp only [turnOf, rotLocal_zero, rotLocal_one, rotLocal_two,
      rotLocal_three, pt_apply_two]

/-! ## 4. The declared cells of a side -/

/-- The declared cells of one input superside, as an index type.  Every cell
of the strip is a `Side4` together with one of these. -/
inductive Slot (n : ℕ) where
  /-- Entry `j` of the input superside word. -/
  | word (j : Fin n)
  /-- Field `f` of record `r` of the resident `enc T` copy. -/
  | enc (r : Fin n) (f : Fin (encFields n))
  /-- Entry `j` of the output row. -/
  | out (j : Fin n)
  /-- The mark bit of entry `j`, lifted one row inward. -/
  | mark (j : Fin n)
  /-- The selection row's marker for entry `j`. -/
  | marker (j : Fin n)
  /-- Cell `i` of the selection row. -/
  | sel (i : Fin (entriesPerSide n))
  /-- Bit `i` of the identified tile's number, opposite entry `j`. -/
  | idbit (j : Fin n) (i : Fin (idW n))

/-- The slot column of a declared cell, along its side. -/
def slotIndex : Slot n → ℤ
  | .word j => ((j : ℕ) : ℤ)
  | .enc r f => (n : ℤ) + ((r : ℕ) : ℤ) * (encFields n : ℤ) + ((f : ℕ) : ℤ)
  | .out j => (entriesPerSide n : ℤ) - 1 - ((j : ℕ) : ℤ)
  | .mark j => ((j : ℕ) : ℤ)
  | .marker j => ((j : ℕ) : ℤ)
  | .sel i => ((i : ℕ) : ℤ)
  | .idbit j _ => ((j : ℕ) : ℤ)

/-- The inward depth of a declared cell's row. -/
def slotDepth : Slot n → ℤ
  | .word _ => 0
  | .out _ => 3
  | .enc _ _ => 8
  | .mark _ => 12
  | .marker _ => 16
  | .sel _ => 20
  | .idbit _ i => 24 + 4 * ((i : ℕ) : ℤ)

/-- The absolute position, in side `s`'s frame, of a declared cell. -/
def cell (s : Side4) (c : Slot n) : Position 3 :=
  frame n s (slotU n (slotIndex n c)) (slotDepth n c) zStrip

/-! ### The named families -/

/-- Entry `j` of side `s`'s input superside word: the cell the neighbouring
supertile writes and the first transducer row reads. -/
def sCell (s : Side4) (j : Fin n) : Position 3 := cell n s (.word j)

/-- Field `f` of record `r` of the `enc T` copy resident on side `s`. -/
def encCell (s : Side4) (r : Fin n) (f : Fin (encFields n)) : Position 3 :=
  cell n s (.enc r f)

/-- Entry `j` of side `s`'s output row, inside the block. -/
def outRowCell (s : Side4) (j : Fin n) : Position 3 := cell n s (.out j)

/-- The mark bit of entry `j` of side `s`. -/
def sMarkCell (s : Side4) (j : Fin n) : Position 3 := cell n s (.mark j)

/-- The selection row's marker for entry `j` of side `s`. -/
def markerCell (s : Side4) (j : Fin n) : Position 3 := cell n s (.marker j)

/-- Cell `i` of side `s`'s selection row. -/
def selRowCell (s : Side4) (i : Fin (entriesPerSide n)) : Position 3 :=
  cell n s (.sel i)

/-- Bit `i` of the identified tile's number opposite entry `j` of side `s`. -/
def sIdCell (s : Side4) (j : Fin n) (i : Fin (idW n)) : Position 3 :=
  cell n s (.idbit j i)

/-- The cell that entry `j` of side `s`'s output row writes.  It sits one row
pitch *outside* the block, which is the point: it is a cell of the
neighbouring supertile.  See `neighbour_superside`. -/
def outCell (s : Side4) (j : Fin n) : Position 3 :=
  frame n s (slotU n ((entriesPerSide n : ℤ) - 1 - ((j : ℕ) : ℤ))) (-1) zStrip

/-- The centre cell of the block, in the competition layer `L0`. -/
def centerCell : Position 3 := pt (mid n) (mid n) zProbe

/-- The cell at which side `s`'s probe enters the competition layer. -/
def probeEntry (s : Side4) : Position 3 := frame n s (mid n) (depth n) zProbe

/-- The `L1` bridge cell above side `s`'s probe entry. -/
def bridgeCell (s : Side4) : Position 3 := frame n s (mid n) (depth n) zBridge

/-- The cell of the neighbouring supertile that side `s` hands off to: the
neighbour's probe entry for the facing side.  See `exit_adjacent`. -/
def exitCell (s : Side4) : Position 3 :=
  frame n s (mid n) (-(depth n) - 1) zProbe

/-- Side `s`'s probe pyramid: the quadrant of the block cut out by the two
diagonals through the centre, truncated at the depth of the strip, in the
competition layer `L0`. -/
def probeRegion (s : Side4) : Set (Position 3) :=
  {p | p 2 = zProbe ∧ depth n ≤ frameV n s p ∧ frameV n s p < frameU n s p ∧
        frameU n s p + frameV n s p < side n - 1}

/-! ## 5. Bounds on the declared cells -/

theorem n_le_entriesPerSide : n ≤ entriesPerSide n :=
  Nat.le_add_right _ _

theorem encFields_bound (r : Fin n) (f : Fin (encFields n)) :
    n + (r : ℕ) * encFields n + (f : ℕ) ≤ entriesPerSide n - 1 := by
  have hr := r.isLt
  have hf := f.isLt
  have hstep : ((r : ℕ) + 1) * encFields n ≤ n * encFields n :=
    Nat.mul_le_mul_right _ hr
  rw [add_mul, one_mul] at hstep
  simp only [entriesPerSide]
  omega

theorem slotIndex_nonneg (c : Slot n) : 0 ≤ slotIndex n c := by
  cases c with
  | word j => simp only [slotIndex]; positivity
  | enc r f => simp only [slotIndex]; positivity
  | out j =>
      have hj := j.isLt
      have hn := n_le_entriesPerSide n
      simp only [slotIndex]
      omega
  | mark j => simp only [slotIndex]; positivity
  | marker j => simp only [slotIndex]; positivity
  | sel i => simp only [slotIndex]; positivity
  | idbit j i => simp only [slotIndex]; positivity

theorem slotIndex_le (c : Slot n) :
    slotIndex n c ≤ (entriesPerSide n : ℤ) - 1 := by
  have hn := n_le_entriesPerSide n
  cases c with
  | word j =>
      have hj := j.isLt
      simp only [slotIndex]
      omega
  | enc r f =>
      have h := encFields_bound n r f
      have hr := r.isLt
      simp only [slotIndex]
      omega
  | out j =>
      have hj := j.isLt
      simp only [slotIndex]
      omega
  | mark j =>
      have hj := j.isLt
      simp only [slotIndex]
      omega
  | marker j =>
      have hj := j.isLt
      simp only [slotIndex]
      omega
  | sel i =>
      have hi := i.isLt
      simp only [slotIndex]
      omega
  | idbit j i =>
      have hj := j.isLt
      simp only [slotIndex]
      omega

theorem slotDepth_nonneg (c : Slot n) : 0 ≤ slotDepth n c := by
  cases c <;> simp only [slotDepth] <;> positivity

theorem slotDepth_le (c : Slot n) : slotDepth n c ≤ vmax n := by
  cases c with
  | idbit j i =>
      have hi := i.isLt
      simp only [slotDepth, vmax]
      omega
  | _ => simp only [slotDepth, vmax]; omega

theorem cell_u_lower (c : Slot n) : gap n ≤ slotU n (slotIndex n c) :=
  slotU_lower n (slotIndex_nonneg n c)

theorem cell_u_upper (c : Slot n) :
    slotU n (slotIndex n c) ≤ side n - 1 - gap n :=
  slotU_upper n (slotIndex_le n c)

/-! ## 6. Blocks -/

/-- The physical origin of the supertile with target coordinates `b`. -/
def blockOrigin (b : Position 2) : Position 3 :=
  pt (side n * b 0) (side n * b 1) 0

/-- Absolute coordinates of a block-local cell.  (The layout spec calls this
`abs`; the name would shadow `abs` on integers, so it is `absCell` here.) -/
def absCell (b : Position 2) (p : Position 3) : Position 3 :=
  Position.translate (blockOrigin n b) p

/-- The block box: the cells of one supertile in local coordinates. -/
def physicalDepth : ℤ := 10

def InBox (p : Position 3) : Prop :=
  0 ≤ p 0 ∧ p 0 < side n ∧ 0 ≤ p 1 ∧ p 1 < side n ∧
    0 ≤ p 2 ∧ p 2 < physicalDepth

theorem frame_inBox {s : Side4} {u v z : ℤ}
    (hu : 0 ≤ u) (hu' : u ≤ side n - 1) (hv : 0 ≤ v) (hv' : v ≤ side n - 1)
    (hz : 0 ≤ z) (hz' : z < physicalDepth) : InBox n (frame n s u v z) := by
  norm_num [physicalDepth] at hz'
  cases s <;>
    simp only [frame, InBox, physicalDepth, pt_apply_zero, pt_apply_one, pt_apply_two] <;>
    omega

/-- The standard `z = 0` slice of the repo's block machinery. -/
def slice : Blocks.SliceEmbedding 2 3 := Blocks.SliceEmbedding.plane2In3

theorem side_ge_six : 6 ≤ side n := by
  rw [side_eq]
  omega

theorem physicalDepth_le_side : physicalDepth ≤ side n := by
  rw [physicalDepth, side_eq]
  omega

theorem ediv_side {q r : ℤ} (h0 : 0 ≤ r) (h1 : r < side n) :
    (side n * q + r) / side n = q := by
  have hne : side n ≠ 0 := by
    have := side_ge_six n
    omega
  have hrw : side n * q + r = r + side n * q := by ring
  rw [hrw, Int.add_mul_ediv_left _ _ hne, Int.ediv_eq_zero_of_lt h0 h1,
    zero_add]

/-- **Every cell of the block box has the block's index.**  Combined with
`block_confined` this is what lets the block machinery read a supertile off
the grid. -/
theorem blockIndex_abs (b : Position 2) (p : Position 3) (hp : InBox n p) :
    Blocks.blockIndex (scale n) (absCell n b p) = slice.embed b := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  have hdepth := physicalDepth_le_side n
  refine pos_ext ?_ ?_ ?_ <;>
    simp only [Blocks.blockIndex, absCell, blockOrigin, slice,
      Blocks.SliceEmbedding.plane2In3_embed, Position.translate_apply,
      pt_apply_zero, pt_apply_one, pt_apply_two, scaleInt_scale]
  · exact ediv_side n h0 h1
  · exact ediv_side n h2 h3
  · rw [zero_add]
    exact Int.ediv_eq_zero_of_lt h4 (by omega)

/-! ## 7. Theorem 1: the families are pairwise disjoint -/

theorem enc_congr {r r' : Fin n} {f f' : Fin (encFields n)}
    (h : (n : ℤ) + ((r : ℕ) : ℤ) * (encFields n : ℤ) + ((f : ℕ) : ℤ)
        = (n : ℤ) + ((r' : ℕ) : ℤ) * (encFields n : ℤ) + ((f' : ℕ) : ℤ)) :
    (Slot.enc r f : Slot n) = Slot.enc r' f' := by
  have hf := f.isLt
  have hf' := f'.isLt
  have hK : 0 < encFields n := by omega
  have hr : (r : ℕ) = (r' : ℕ) := by
    rcases lt_trichotomy (r : ℕ) (r' : ℕ) with hlt | heq | hgt
    · exfalso
      have hstep : ((r : ℕ) + 1) * encFields n ≤ (r' : ℕ) * encFields n :=
        Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at hstep
      have : (((r : ℕ) * encFields n : ℕ) : ℤ) + (encFields n : ℤ)
          ≤ (((r' : ℕ) * encFields n : ℕ) : ℤ) := by exact_mod_cast hstep
      push_cast at this
      omega
    · exact heq
    · exfalso
      have hstep : ((r' : ℕ) + 1) * encFields n ≤ (r : ℕ) * encFields n :=
        Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at hstep
      have : (((r' : ℕ) * encFields n : ℕ) : ℤ) + (encFields n : ℤ)
          ≤ (((r : ℕ) * encFields n : ℕ) : ℤ) := by exact_mod_cast hstep
      push_cast at this
      omega
  have hff : (f : ℕ) = (f' : ℕ) := by
    rw [hr] at h
    omega
  cases Fin.eq_of_val_eq hr
  cases Fin.eq_of_val_eq hff
  rfl

theorem idbit_congr {j j' : Fin n} {i i' : Fin (idW n)}
    (hj : (j : ℕ) = (j' : ℕ)) (hi : (i : ℕ) = (i' : ℕ)) :
    (Slot.idbit j i : Slot n) = Slot.idbit j' i' := by
  cases Fin.eq_of_val_eq hj
  cases Fin.eq_of_val_eq hi
  rfl

/-- Slot column and row depth together name a declared cell. -/
theorem slot_ext {c d : Slot n}
    (hi : slotIndex n c = slotIndex n d)
    (hd : slotDepth n c = slotDepth n d) : c = d := by
  cases c <;> cases d <;>
    first
      | rfl
      | (exfalso; simp only [slotDepth] at hd; omega)
      | exact congrArg _
          (Fin.eq_of_val_eq (by simp only [slotIndex] at hi; omega))
      | exact idbit_congr n (by simp only [slotIndex] at hi; omega)
          (by simp only [slotDepth] at hd; omega)
      | exact enc_congr n (by simpa only [slotIndex] using hi)

/-- **Theorem 1 (declared cells).**  The map sending a side and a slot to its
cell is injective: the seven families of one side are pairwise disjoint, each
family is injective in its indices, and the four sides never collide. -/
theorem families_disjoint :
    Function.Injective (fun sc : Side4 × Slot n => cell n sc.1 sc.2) := by
  rintro ⟨s, c⟩ ⟨t, d⟩ h
  simp only [cell] at h
  have hst : s = t :=
    frame_side n h (cell_u_lower n c) (cell_u_upper n c)
      (slotDepth_nonneg n c) (slotDepth_le n c) (cell_u_lower n d)
      (cell_u_upper n d) (slotDepth_nonneg n d) (slotDepth_le n d)
  subst hst
  obtain ⟨hu, hv, -⟩ := frame_inj n h
  have hi : slotIndex n c = slotIndex n d := by
    simp only [slotU, cp] at hu
    omega
  rw [slot_ext n hi hv]

/-- The centre is not a strip cell: it is in a different plane. -/
theorem center_ne_cell (s : Side4) (c : Slot n) :
    centerCell n ≠ cell n s c := by
  intro h
  have := congrFun h 2
  simp only [centerCell, cell, pt_apply_two, frame_apply_two, zProbe,
    zStrip] at this
  omega

/-- No strip cell lies in any probe pyramid: again, different planes. -/
theorem cell_not_mem_probe (s t : Side4) (c : Slot n) :
    cell n s c ∉ probeRegion n t := by
  intro h
  have h2 := h.1
  simp only [cell, frame_apply_two, zStrip, zProbe] at h2
  omega

/-- The centre lies in no probe pyramid: the pyramids stop at the diagonals,
which meet exactly at the centre. -/
theorem center_not_mem_probe (s : Side4) : centerCell n ∉ probeRegion n s := by
  intro h
  obtain ⟨-, -, hlt, -⟩ := h
  have hmid := mid_eq n
  cases s <;>
    simp only [centerCell, frameU, frameV, pt_apply_zero, pt_apply_one]
      at hlt <;>
    omega

/-- **Theorem 1 (probes).**  Two different sides' probe pyramids are
disjoint: the four quadrants are cut out by the block's diagonals. -/
theorem probe_disjoint {s t : Side4} (hst : s ≠ t) :
    Disjoint (probeRegion n s) (probeRegion n t) := by
  rw [Set.disjoint_left]
  rintro p ⟨-, h1, h2, h3⟩ ⟨-, h4, h5, h6⟩
  have hd := depth_nonneg n
  cases s <;> cases t <;>
    simp only [frameU, frameV] at h1 h2 h3 h4 h5 h6 <;>
    first
      | exact hst rfl
      | omega

/-! ## 8. Theorem 2: block confinement -/

/-- **Theorem 2.**  Every declared cell of a block, and every cell of its
probe pyramids, lies in that block's box; so its `blockIndex` is the block. -/
theorem block_confined (s : Side4) (c : Slot n) :
    InBox n (cell n s c) ∧
      InBox n (centerCell n) ∧
      InBox n (probeEntry n s) ∧
      InBox n (bridgeCell n s) ∧
      (∀ p ∈ probeRegion n s, InBox n p) := by
  have hgap : 0 ≤ gap n := by simp only [gap]; positivity
  have hvm := vmax_lt_side n
  have hvn := vmax_nonneg n
  have hmid := mid_eq n
  have hdm := depth_lt_mid n
  have hdn := depth_nonneg n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine frame_inBox n ?_ ?_ (slotDepth_nonneg n c) ?_
      (by norm_num [zStrip]) (by norm_num [zStrip, physicalDepth])
    · have := cell_u_lower n c
      omega
    · have := cell_u_upper n c
      omega
    · have := slotDepth_le n c
      omega
  · simp only [centerCell, InBox, physicalDepth, pt_apply_zero, pt_apply_one,
      pt_apply_two, zProbe]
    omega
  · exact frame_inBox n (by omega) (by omega) (by omega) (by omega)
      (by norm_num [zProbe]) (by norm_num [zProbe, physicalDepth])
  · exact frame_inBox n (by omega) (by omega) (by omega) (by omega)
      (by norm_num [zBridge]) (by norm_num [zBridge, physicalDepth])
  · rintro p ⟨hz, h1, h2, h3⟩
    simp only [zProbe] at hz
    cases s <;>
      simp only [frameU, frameV] at h1 h2 h3 <;>
      (simp only [InBox, physicalDepth]; omega)

/-! ## 9. Theorem 3: the neighbour seam -/

/-- The compass step of a side, in coordinates. -/
def stepOf : Side4 → Position 2
  | .N => pt2 0 1
  | .E => pt2 1 0
  | .S => pt2 0 (-1)
  | .W => pt2 (-1) 0

theorem stepOf_eq (s : Side4) : (Side4.dir s).step = stepOf s := by
  cases s <;> (funext i; fin_cases i) <;>
    simp [Side4.dir, Direction.step, stepOf, pt2, AxisSign.coefficient]

/-- **The seam law of the side frames.**  Crossing the boundary of a block in
the direction of side `s` reverses the frame: depth `v` on side `s` of block
`b` is depth `-1 - v` on side `s.opp` of the neighbour, at the mirrored
column.  Both `neighbour_superside` and `exit_adjacent` are instances. -/
theorem absCell_frame_seam (b : Position 2) (s : Side4) (u v z : ℤ) :
    absCell n b (frame n s u v z)
      = absCell n (b + (Side4.dir s).step)
          (frame n s.opp (side n - 1 - u) (-1 - v) z) := by
  cases s <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [absCell, blockOrigin, frame, Side4.opp, stepOf_eq, stepOf,
      Position.translate_apply, Pi.add_apply, pt_apply_zero, pt_apply_one,
      pt_apply_two, pt2_apply_zero, pt2_apply_one] <;>
    ring

/-- **Theorem 3 (the H3 seam).**  Entry `j` of side `s`'s output row of block
`b` writes exactly entry `j` of the input superside word of the facing side of
the neighbouring block.  Exact, for all four sides, with the same index `j`:
this is what fixes the clockwise entry-indexing convention. -/
theorem neighbour_superside (b : Position 2) (s : Side4) (j : Fin n) :
    absCell n b (outCell n s j)
      = absCell n (b + (Side4.dir s).step) (sCell n s.opp j) := by
  rw [outCell, absCell_frame_seam]
  congr 1
  rw [slotU_mirror]
  simp only [sCell, cell, slotIndex, slotDepth]
  norm_num

/-- The output row cell sits one row pitch inside the cell it writes. -/
theorem outCell_eq_outRow_shift (s : Side4) (j : Fin n) :
    outCell n s j
      = frame n s (slotU n (slotIndex n (Slot.out j)))
          (slotDepth n (Slot.out j) - rp) zStrip := by
  simp only [outCell, slotIndex, slotDepth, rp]
  norm_num

/-! ## 10. Theorem 4: the probe handoff -/

/-- Side `s`'s probe entry really is in side `s`'s probe pyramid. -/
theorem probeEntry_mem (s : Side4) : probeEntry n s ∈ probeRegion n s := by
  have hmid := mid_eq n
  have hdm := depth_lt_mid n
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [probeEntry, frame_apply_two]
  · simp only [probeEntry, frameV_frame]
    exact le_refl _
  · simp only [probeEntry, frameU_frame, frameV_frame]
    omega
  · simp only [probeEntry, frameU_frame, frameV_frame]
    omega

/-- **Theorem 4.**  Side `s`'s exit cell is exactly the neighbouring block's
entry cell for the probe of the facing side. -/
theorem exit_adjacent (b : Position 2) (s : Side4) :
    absCell n b (exitCell n s)
      = absCell n (b + (Side4.dir s).step) (probeEntry n s.opp)
      ∧ probeEntry n s.opp ∈ probeRegion n s.opp := by
  refine ⟨?_, probeEntry_mem n s.opp⟩
  have hmid := mid_eq n
  rw [exitCell, absCell_frame_seam]
  congr 1
  simp only [probeEntry]
  congr 1
  · omega
  · omega

/-! ## 11. Theorem 5: rotation coherence -/

/-- **Theorem 5.**  Every family of side `s` is the image of the canonical
north family under the repo's quarter turn `turnOf s`; and the probe pyramids
correspond under the same rotation.  One east-west gadget proof serves all
four sides. -/
theorem rotation_coherent (s : Side4) :
    (∀ c : Slot n, cell n s c = rotLocal n (turnOf s) (cell n .N c)) ∧
      (∀ j : Fin n, outCell n s j = rotLocal n (turnOf s) (outCell n .N j)) ∧
      probeEntry n s = rotLocal n (turnOf s) (probeEntry n .N) ∧
      bridgeCell n s = rotLocal n (turnOf s) (bridgeCell n .N) ∧
      exitCell n s = rotLocal n (turnOf s) (exitCell n .N) ∧
      centerCell n = rotLocal n (turnOf s) (centerCell n) ∧
      (∀ p : Position 3,
        p ∈ probeRegion n .N ↔ rotLocal n (turnOf s) p ∈ probeRegion n s) := by
  have hmid := mid_eq n
  refine ⟨fun c => ?_, fun j => ?_, ?_, ?_, ?_, ?_, fun p => ?_⟩
  · simp only [cell]
    exact frame_rot n s _ _ _
  · simp only [outCell]
    exact frame_rot n s _ _ _
  · simp only [probeEntry]
    exact frame_rot n s _ _ _
  · simp only [bridgeCell]
    exact frame_rot n s _ _ _
  · simp only [exitCell]
    exact frame_rot n s _ _ _
  · have hc : ∀ t : Side4, centerCell n = frame n t (mid n) (mid n) zProbe := by
      intro t
      cases t <;>
        (refine pos_ext ?_ ?_ ?_) <;>
        simp only [centerCell, frame, pt_apply_zero, pt_apply_one,
          pt_apply_two] <;>
        first
          | rfl
          | omega
    calc centerCell n = frame n s (mid n) (mid n) zProbe := hc s
      _ = rotLocal n (turnOf s) (frame n .N (mid n) (mid n) zProbe) :=
            frame_rot n s _ _ _
      _ = rotLocal n (turnOf s) (centerCell n) := by rw [← hc .N]
  · simp only [probeRegion, Set.mem_setOf_eq, frameU_rot, frameV_rot,
      rotLocal_apply_two]

/-! ## 12. Layer discipline -/

/-! ## 13. Scale -/

theorem scale_pos : 0 < (scale n : ℕ) := scaleNat_pos n

/-- The supertile scale is monotone in the target tile count. -/
theorem scale_mono {m : ℕ} (h : n ≤ m) : (scale n : ℕ) ≤ (scale m : ℕ) := by
  have hw : idW n ≤ idW m := Nat.size_le_size h
  have hK : encFields n ≤ encFields m := by
    simp only [encFields]
    omega
  have hE : entriesPerSide n ≤ entriesPerSide m := by
    simp only [entriesPerSide]
    have := Nat.mul_le_mul h hK
    omega
  change scaleNat n ≤ scaleNat m
  simp only [scaleNat, sideCols, margin]
  omega

/-! ## 14. Axiom audit -/

section Audit

open Tile.Section4.Paper.GridLayout

#print axioms families_disjoint
#print axioms block_confined
#print axioms neighbour_superside
#print axioms exit_adjacent
#print axioms rotation_coherent
#print axioms blockIndex_abs
#print axioms probe_disjoint

end Audit

end GridLayout
end Paper
end Section4
end Tile
