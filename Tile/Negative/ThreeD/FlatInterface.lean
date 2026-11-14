/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.Counting
public import Tile.Negative.FlatInterface
public import Tile.Blocks.Index
public import Tile.Movies.BondTrace
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Finite physical carrier for a flat bottom-arm cut, three-dimensional simulator

The target system stays two-dimensional; only the simulator lives in `ℤ³` and
is decoded through the slice embedding `plane2In3`.  The represented bottom arm
is therefore still one macroblock thick and runs along the `x` axis, but its
face-only clean neighbourhood is now the five-macroblock *transverse cross*

* the arm block itself, at macro-row `-3` and macro-height `0`;
* its two `y`-neighbours, macro-rows `-4` and `-2` at macro-height `0`;
* its two `z`-neighbours, macro-row `-3` at macro-heights `-1` and `+1`.

A cut orthogonal to the arm is a plane `x = m · cut`.  Inside one macroblock of
the cross that plane meets `m · m` physical cells (one free offset along `y`,
one along `z`), and each physical crossing can be observed from either of the
two owner orientations.  The carrier therefore has exactly

  `2 · 5 · m² = 10 m² = flatArmSlotCapacity 3 m`

oriented faces.  The paper's planar `6m` count is *not* valid here and is never
used; `flatArmSlotCapacity` is the dimension-generic quantity and this file
instantiates it at dimension three.  As in two dimensions, membership in the
carrier is always established from coordinates, never read off a picture.
-/

namespace Tile
namespace Negative
namespace ThreeD

open Geometry

/-- An oriented slot of the three-dimensional flat-arm carrier: an owner
orientation across the cut, one of the five macroblocks of the transverse
cross, and the two free within-block offsets (`y` then `z`). -/
abbrev ArmSlot3 (scale : ℕ+) :=
  Geometry.AxisSign × Fin 5 × Fin scale × Fin scale

/-- The abstract slot type has the dimension-three capacity `10 m²`.  This is
where the five-block transverse cross and the two transverse offsets are
reconciled with the generic `flatArmSlotCapacity`. -/
theorem card_armSlot3 (scale : ℕ+) :
    Fintype.card (ArmSlot3 scale) =
      flatArmSlotCapacity 3 (scale : ℕ) := by
  have hsign : Fintype.card Geometry.AxisSign = 2 := by decide
  change Fintype.card
      (Geometry.AxisSign × Fin 5 × Fin scale × Fin scale) =
    flatArmSlotCapacity 3 (scale : ℕ)
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [hsign, flatArmSlotCapacity_three]
  ring

/-! ## The transverse cross

In two dimensions the three legal macroblock rows `-4, -3, -2` form an
interval, and the 2D file indexes them by `Fin 3` through `i ↦ i - 4`.  In
three dimensions the five legal macroblocks are **not** an interval of any
single coordinate: they are the face-neighbourhood cross of the arm block
`(-3, 0)` inside the `(row, height)` plane.  They are therefore listed
explicitly, and the only property the rest of the file needs is that the
listing is injective. -/

/-- Macro-row (`y`-block coordinate) of the five transverse cross blocks:
the arm block, its two `y`-neighbours, and the two `z`-shadows of the arm. -/
def crossRow : Fin 5 → ℤ := ![-3, -4, -2, -3, -3]

/-- Macro-height (`z`-block coordinate) of the same five blocks.  The arm and
its `y`-neighbours sit on the decoded slice `z = 0`; the last two entries are
the `z = ±1` shadows, which are exactly the blocks the planar picture is
silent about. -/
def crossHeight : Fin 5 → ℤ := ![0, 0, 0, -1, 1]

/-- The five cross blocks are pairwise distinct, so a slot index is recoverable
from the macroblock it names.  This replaces the 2D interval arithmetic
`i ↦ i - 4`, which has no three-dimensional analogue. -/
theorem crossBlock_injective :
    Function.Injective (fun i : Fin 5 => (crossRow i, crossHeight i)) := by
  decide

/-- The macro-row of the block named by a slot. -/
def armSlotRow3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  crossRow slot.2.1

/-- The macro-height of the block named by a slot. -/
def armSlotHeight3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  crossHeight slot.2.1

/-- Physical `y` coordinate of a slot: its macroblock row scaled up, plus the
free within-block offset along `y`. -/
def armSlotY3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  Blocks.scaleInt scale * armSlotRow3 slot + ((slot.2.2.1 : ℕ) : ℤ)

/-- Physical `z` coordinate of a slot.  This coordinate does not exist in the
two-dimensional file; it is the second transverse degree of freedom that turns
the `6m` count into `10m²`. -/
def armSlotZ3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  Blocks.scaleInt scale * armSlotHeight3 slot + ((slot.2.2.2 : ℕ) : ℤ)

/-! ## The oriented carrier faces

The `x` coordinate of a slot is dimension-free: the cut is the macroblock
boundary `x = m · cut`, the `.positive` owner is the cell just west of it
looking east, the `.negative` owner is the cell just east of it looking west.
That is exactly `Negative.armSlotX`, which is reused verbatim rather than
restated. -/

/-- The exact oriented physical face named by one normalized slot.  Its cell is
`(armSlotX, armSlotY3, armSlotZ3)` and its direction is the `x` axis with the
owner's sign, so the face is always orthogonal to the arm. -/
def faceOfArmSlot3 (scale : ℕ+) (cut : ℤ) (slot : ArmSlot3 scale) :
    Geometry.Face 3 :=
  Geometry.Face.based
    ![armSlotX scale cut slot.1, armSlotY3 slot, armSlotZ3 slot]
    ⟨0, slot.1⟩

/-- All oriented physical faces in the safe three-dimensional flat-arm
carrier. -/
def flatArmFaces3 (scale : ℕ+) (cut : ℤ) : Finset (Geometry.Face 3) :=
  Finset.univ.image (faceOfArmSlot3 scale cut)

@[simp]
theorem mem_flatArmFaces3_iff (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) :
    face ∈ flatArmFaces3 scale cut ↔
      ∃ slot : ArmSlot3 scale, faceOfArmSlot3 scale cut slot = face := by
  simp [flatArmFaces3]

/-- The carrier cardinal is bounded by the dimension-generic capacity, which
at dimension three specializes to `10 m²`.  Injectivity is unnecessary for the
safe bound. -/
theorem card_flatArmFaces3_le (scale : ℕ+) (cut : ℤ) :
    (flatArmFaces3 scale cut).card ≤
      flatArmSlotCapacity 3 (scale : ℕ) := by
  calc
    (flatArmFaces3 scale cut).card ≤
        (Finset.univ : Finset (ArmSlot3 scale)).card :=
      Finset.card_image_le
    _ = flatArmSlotCapacity 3 (scale : ℕ) := card_armSlot3 scale

@[simp]
theorem faceOfArmSlot3_direction (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).direction = ⟨0, slot.1⟩ := rfl

@[simp]
theorem faceOfArmSlot3_cell_x (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).cell 0 = armSlotX scale cut slot.1 := rfl

@[simp]
theorem faceOfArmSlot3_cell_y (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).cell 1 = armSlotY3 slot := rfl

@[simp]
theorem faceOfArmSlot3_cell_z (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).cell 2 = armSlotZ3 slot := rfl

/-- The macro-row of a carrier face is the cross entry chosen by its slot. -/
@[simp]
theorem faceOfArmSlot3_blockRow (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    Blocks.blockIndex scale (faceOfArmSlot3 scale cut slot).cell 1 =
      armSlotRow3 slot :=
  (Blocks.ediv_emod_cell scale (armSlotRow3 slot) slot.2.2.1).1

/-- The macro-height of a carrier face is the cross entry chosen by its slot.
This lemma has no two-dimensional counterpart: it is the statement that the
second transverse offset never leaves its macroblock. -/
@[simp]
theorem faceOfArmSlot3_blockHeight (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    Blocks.blockIndex scale (faceOfArmSlot3 scale cut slot).cell 2 =
      armSlotHeight3 slot :=
  (Blocks.ediv_emod_cell scale (armSlotHeight3 slot) slot.2.2.2).1

/-- The slot coordinates are a genuine indexing of oriented owner faces, not
merely a surjective cardinality bound.  The owner sign is read off the face
direction, the cross block is read off the pair of macro coordinates (this is
where `crossBlock_injective` replaces the 2D row arithmetic), and the two
transverse offsets are then read off the physical `y` and `z` coordinates. -/
theorem faceOfArmSlot3_injective (scale : ℕ+) (cut : ℤ) :
    Function.Injective (faceOfArmSlot3 scale cut) := by
  intro first second hface
  have hsign : first.1 = second.1 := by
    have hdirection := congrArg
      (fun face : Geometry.Face 3 => face.direction.sign) hface
    simpa [faceOfArmSlot3] using hdirection
  have hrow : armSlotRow3 first = armSlotRow3 second := by
    have hblock := congrArg
      (fun face : Geometry.Face 3 =>
        (Blocks.blockIndex scale face.cell) 1) hface
    rwa [faceOfArmSlot3_blockRow, faceOfArmSlot3_blockRow] at hblock
  have hheight : armSlotHeight3 first = armSlotHeight3 second := by
    have hblock := congrArg
      (fun face : Geometry.Face 3 =>
        (Blocks.blockIndex scale face.cell) 2) hface
    rwa [faceOfArmSlot3_blockHeight, faceOfArmSlot3_blockHeight] at hblock
  have hcross : first.2.1 = second.2.1 :=
    crossBlock_injective (Prod.ext hrow hheight)
  have hoffsetY : first.2.2.1 = second.2.2.1 := by
    apply Fin.ext
    have hy := congrArg (fun face : Geometry.Face 3 => face.cell 1) hface
    rw [faceOfArmSlot3_cell_y, faceOfArmSlot3_cell_y] at hy
    simp only [armSlotY3] at hy
    rw [hrow] at hy
    omega
  have hoffsetZ : first.2.2.2 = second.2.2.2 := by
    apply Fin.ext
    have hz := congrArg (fun face : Geometry.Face 3 => face.cell 2) hface
    rw [faceOfArmSlot3_cell_z, faceOfArmSlot3_cell_z] at hz
    simp only [armSlotZ3] at hz
    rw [hheight] at hz
    omega
  exact Prod.ext hsign (Prod.ext hcross (Prod.ext hoffsetY hoffsetZ))

/-- The exact three-dimensional carrier has the advertised `10 m²` slots. -/
theorem card_flatArmFaces3 (scale : ℕ+) (cut : ℤ) :
    (flatArmFaces3 scale cut).card = flatArmSlotCapacity 3 (scale : ℕ) := by
  rw [flatArmFaces3, Finset.card_image_of_injective _
    (faceOfArmSlot3_injective scale cut)]
  exact card_armSlot3 scale

/-! ## Coordinate normal form

In two dimensions the legal macroblock rows form the interval `[-4, -2]`, so
the 2D membership normal form is an inequality that `omega` can consume
directly.  In three dimensions the legal macroblocks are a cross, not a box:
`(-4, ±1)`, `(-2, ±1)` and every `|height| ≥ 2` block are all illegal even
though they satisfy the separate coordinate bounds.  The normal form is
therefore the explicit five-block disjunction below, from which the two
coordinate bounds are derived rather than assumed. -/

/-- The macroblock `(row, height)` lies in the transverse cross of the arm:
the arm block `(-3, 0)`, its two `y`-neighbours, or its two `z`-shadows. -/
def InArmCross (row height : ℤ) : Prop :=
  (row = -3 ∧ height = 0) ∨ (row = -4 ∧ height = 0) ∨
    (row = -2 ∧ height = 0) ∨ (row = -3 ∧ height = -1) ∨
      (row = -3 ∧ height = 1)

/-- The cross predicate is exactly the range of the five-block listing. -/
theorem inArmCross_iff_exists_index (row height : ℤ) :
    InArmCross row height ↔
      ∃ i : Fin 5, crossRow i = row ∧ crossHeight i = height := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    fin_cases i <;> simp [InArmCross, crossRow, crossHeight]

/-- Every slot names a cross block. -/
theorem inArmCross_armSlot3 {scale : ℕ+} (slot : ArmSlot3 scale) :
    InArmCross (armSlotRow3 slot) (armSlotHeight3 slot) :=
  (inArmCross_iff_exists_index _ _).mpr ⟨slot.2.1, rfl, rfl⟩

/-- Derived macro-row bound: the carrier still lives in the three bottom rows
of the two-dimensional picture. -/
theorem InArmCross.row_bounds {row height : ℤ} (hcross : InArmCross row height) :
    -4 ≤ row ∧ row ≤ -2 := by
  rcases hcross with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    exact ⟨by norm_num, by norm_num⟩

/-- Derived macro-height bound: a carrier face never leaves the decoded slice
by more than one macroblock. -/
theorem InArmCross.height_bounds {row height : ℤ}
    (hcross : InArmCross row height) : -1 ≤ height ∧ height ≤ 1 := by
  rcases hcross with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact ⟨by norm_num, by norm_num⟩

/-- The cross is thin off the slice: the only blocks at macro-height `±1` are
the two shadows of the arm block itself.  This is the named fact that the
`y`-neighbour rows have no off-slice carrier, so a boundary face at height
`±1` and row `-4` or `-2` is not a carrier face. -/
theorem InArmCross.row_eq_of_height_ne_zero {row height : ℤ}
    (hcross : InArmCross row height) (hheight : height ≠ 0) : row = -3 := by
  rcases hcross with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact absurd rfl hheight
  · exact absurd rfl hheight
  · exact absurd rfl hheight
  · rfl
  · rfl

/-- Sufficient condition for carrier membership: a face orthogonal to the arm,
based on the correct side of the cut, whose macroblock is the cross block
named by `i`.  The two within-block offsets are recovered by Euclidean
division, never chosen by inspection. -/
theorem mem_flatArmFaces3_of_cross (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) (i : Fin 5)
    (haxis : face.direction.axis = 0)
    (hx : face.cell 0 = armSlotX scale cut face.direction.sign)
    (hrow : Blocks.blockIndex scale face.cell 1 = crossRow i)
    (hheight : Blocks.blockIndex scale face.cell 2 = crossHeight i) :
    face ∈ flatArmFaces3 scale cut := by
  refine (mem_flatArmFaces3_iff scale cut face).mpr
    ⟨(face.direction.sign, i, Blocks.offset scale face.cell 1,
      Blocks.offset scale face.cell 2), ?_⟩
  apply Geometry.Face.ext
  · ext j
    have hdecompose := Blocks.cellOf_address scale face.cell
    fin_cases j
    · simpa using hx.symm
    · have hcoordinate := congrFun hdecompose 1
      change Blocks.scaleInt scale * (Blocks.blockIndex scale face.cell) 1 +
        (((Blocks.offset scale face.cell 1 : Fin scale) : ℕ) : ℤ) =
          face.cell 1 at hcoordinate
      rw [hrow] at hcoordinate
      simpa [faceOfArmSlot3, armSlotY3, armSlotRow3] using hcoordinate
    · have hcoordinate := congrFun hdecompose 2
      change Blocks.scaleInt scale * (Blocks.blockIndex scale face.cell) 2 +
        (((Blocks.offset scale face.cell 2 : Fin scale) : ℕ) : ℤ) =
          face.cell 2 at hcoordinate
      rw [hheight] at hcoordinate
      simpa [faceOfArmSlot3, armSlotZ3, armSlotHeight3] using hcoordinate
  · apply Geometry.Direction.ext
    · simpa using haxis.symm
    · rfl

/-- Coordinate normal form for the flat carrier.  This is the elimination rule
used after classifying an arbitrary boundary face; it avoids choosing a slot by
visual inspection, and in three dimensions it also records which macro-heights
are legal. -/
theorem mem_flatArmFaces3_iff_coordinates (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) :
    face ∈ flatArmFaces3 scale cut ↔
      face.direction.axis = 0 ∧
        face.cell 0 = armSlotX scale cut face.direction.sign ∧
          InArmCross (Blocks.blockIndex scale face.cell 1)
            (Blocks.blockIndex scale face.cell 2) := by
  constructor
  · intro hface
    rcases (mem_flatArmFaces3_iff scale cut face).mp hface with ⟨slot, rfl⟩
    exact ⟨rfl, rfl, by
      rw [faceOfArmSlot3_blockRow, faceOfArmSlot3_blockHeight]
      exact inArmCross_armSlot3 slot⟩
  · rintro ⟨haxis, hx, hcross⟩
    rcases (inArmCross_iff_exists_index _ _).mp hcross with ⟨i, hrow, hheight⟩
    exact mem_flatArmFaces3_of_cross scale cut face i haxis hx hrow.symm
      hheight.symm

/-! ## Crossing a carrier face

Every carrier face is orthogonal to the arm, so stepping across one changes
only the `x` coordinate.  In two dimensions this is the single arithmetic fact
hidden by the visual phrase "the whole cut stays in the three bottom rows"; in
three dimensions it splits into two, because there are now two transverse
coordinates to preserve. -/

/-- Crossing a flat-arm carrier face cannot change the macroblock row. -/
theorem flatArmFace3_neighbor_blockRow_eq (scale : ℕ+) (cut : ℤ)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    Blocks.blockIndex scale face.neighbor 1 =
      Blocks.blockIndex scale face.cell 1 := by
  have haxis := (mem_flatArmFaces3_iff_coordinates scale cut face).mp hface |>.1
  have hcoordinate : face.neighbor 1 = face.cell 1 := by
    simp [Geometry.Face.neighbor, Geometry.Position.translate,
      Geometry.Direction.step, haxis]
  change Int.ediv (face.neighbor 1) (Blocks.scaleInt scale) =
    Int.ediv (face.cell 1) (Blocks.scaleInt scale)
  rw [hcoordinate]

/-- Crossing a flat-arm carrier face cannot change the macroblock height
either, so a bond observed on the carrier never moves between the decoded
slice and one of its shadows. -/
theorem flatArmFace3_neighbor_blockHeight_eq (scale : ℕ+) (cut : ℤ)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    Blocks.blockIndex scale face.neighbor 2 =
      Blocks.blockIndex scale face.cell 2 := by
  have haxis := (mem_flatArmFaces3_iff_coordinates scale cut face).mp hface |>.1
  have hcoordinate : face.neighbor 2 = face.cell 2 := by
    simp [Geometry.Face.neighbor, Geometry.Position.translate,
      Geometry.Direction.step, haxis]
  change Int.ediv (face.neighbor 2) (Blocks.scaleInt scale) =
    Int.ediv (face.cell 2) (Blocks.scaleInt scale)
  rw [hcoordinate]

/-- Two slots based at the same physical cell necessarily have the same owner
orientation.  The two orientations live on opposite sides of the cut, so this
is a statement about the `x` coordinate only and is unchanged from the planar
argument. -/
theorem armSlot3_sign_eq_of_cell_eq (scale : ℕ+) (cut : ℤ)
    {first second : ArmSlot3 scale}
    (hcell : (faceOfArmSlot3 scale cut first).cell =
      (faceOfArmSlot3 scale cut second).cell) :
    first.1 = second.1 := by
  have hx := congrFun hcell 0
  cases hfirst : first.1
  all_goals cases hsecond : second.1
  all_goals simp [faceOfArmSlot3, armSlotX, hfirst, hsecond] at hx ⊢
  all_goals omega

/-! ## Normalizing a carrier face to a finite observable

The pigeonhole step downstream compares two sampled cuts, so a carrier face
must be turned into a datum that does not mention the cut.  Nothing here is
dimension-specific beyond the slot type; only the injectivity input changes. -/

/-- Recover the unique abstract slot of a carrier face.  The fallback branch
is never used by the confinement theorems. -/
noncomputable def armSlotOfFace3 (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) : ArmSlot3 scale :=
  if hface : face ∈ flatArmFaces3 scale cut then
    Classical.choose ((mem_flatArmFaces3_iff scale cut face).mp hface)
  else
    (.negative, ⟨0, by omega⟩, ⟨0, scale.pos⟩, ⟨0, scale.pos⟩)

theorem faceOfArmSlot3_armSlotOfFace3 (scale : ℕ+) (cut : ℤ)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    faceOfArmSlot3 scale cut (armSlotOfFace3 scale cut face) = face := by
  simp only [armSlotOfFace3, dif_pos hface]
  exact Classical.choose_spec
    ((mem_flatArmFaces3_iff scale cut face).mp hface)

/-- Normalize a physical carrier face to a cut-independent finite slot. -/
noncomputable def normalizedArmSlot3 (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) : Fin (Fintype.card (ArmSlot3 scale)) :=
  Fintype.equivFin (ArmSlot3 scale) (armSlotOfFace3 scale cut face)

theorem normalizedArmSlot3_injective_on (scale : ℕ+) (cut : ℤ)
    {first second : Geometry.Face 3}
    (hfirst : first ∈ flatArmFaces3 scale cut)
    (hsecond : second ∈ flatArmFaces3 scale cut)
    (heq : normalizedArmSlot3 scale cut first =
      normalizedArmSlot3 scale cut second) :
    first = second := by
  have hslot : armSlotOfFace3 scale cut first =
      armSlotOfFace3 scale cut second :=
    (Fintype.equivFin (ArmSlot3 scale)).injective heq
  calc
    first = faceOfArmSlot3 scale cut (armSlotOfFace3 scale cut first) :=
      (faceOfArmSlot3_armSlotOfFace3 scale cut hfirst).symm
    _ = faceOfArmSlot3 scale cut (armSlotOfFace3 scale cut second) :=
      congrArg (faceOfArmSlot3 scale cut) hslot
    _ = second := faceOfArmSlot3_armSlotOfFace3 scale cut hsecond

/-- Finite observable carried by one event after normalizing the cut. -/
noncomputable def flatEventCode3 {Label : Type*} (scale : ℕ+) (cut : ℤ)
    (event : Movies.Event 3 Label) :
    Fin (Fintype.card (ArmSlot3 scale)) × Label :=
  (normalizedArmSlot3 scale cut event.face, event.label)

/-- On carrier events, the normalized slot and glue recover the complete
oriented event. -/
theorem flatEventCode3_injective_on
    {Label : Type*} (scale : ℕ+) (cut : ℤ)
    {first second : Movies.Event 3 Label}
    (hfirst : first.face ∈ flatArmFaces3 scale cut)
    (hsecond : second.face ∈ flatArmFaces3 scale cut)
    (heq : flatEventCode3 scale cut first = flatEventCode3 scale cut second) :
    first = second := by
  have hface := normalizedArmSlot3_injective_on scale cut hfirst hsecond
    (congrArg Prod.fst heq)
  apply Movies.Event.ext
  · simpa [Movies.Event.face] using congrArg Geometry.Face.cell hface
  · simpa [Movies.Event.face] using congrArg Geometry.Face.direction hface
  · exact congrArg Prod.snd heq

/-- A physical placement can meet one flat cut plane in at most one owner
face.  Consequently every nonempty bonded batch confined to the carrier is a
singleton, which removes the batch-delimiter factor from the movie count.  The
argument uses only that carrier faces are orthogonal to the arm and that the
owner sign is determined by the cell, so it is insensitive to the extra
transverse coordinate. -/
theorem bondBatch3_events_singleton_of_flat
    {Label : Type*} [DecidableEq Label]
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 3 (ATAM.GluePort Label))
    (window : Geometry.Window 3)
    {S : ATAM.System 3 Label} {placement : S.Placement}
    {batch : Movies.Batch 3 Label}
    (hbatch : Movies.bondBatchOf glue final window placement = some batch)
    (hflat : ∀ event ∈ batch.events,
      event.face ∈ flatArmFaces3 scale cut) :
    ∃ event, batch.events = [event] := by
  have hnonempty := Movies.bondBatch_events_nonempty glue final window hbatch
  cases hevents : batch.events with
  | nil => exact (hnonempty hevents).elim
  | cons first rest =>
      have hrest : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro second hsecond
        have hfirstMem : first ∈ batch.events := by simp [hevents]
        have hsecondMem : second ∈ batch.events := by simp [hevents, hsecond]
        have hfirstGenerated := Movies.event_of_bondBatchOf_eq_some glue
          final window hbatch hfirstMem
        have hsecondGenerated := Movies.event_of_bondBatchOf_eq_some glue
          final window hbatch hsecondMem
        rcases (mem_flatArmFaces3_iff scale cut first.face).mp
            (hflat first hfirstMem) with ⟨firstSlot, hfirstSlot⟩
        rcases (mem_flatArmFaces3_iff scale cut second.face).mp
            (hflat second hsecondMem) with ⟨secondSlot, hsecondSlot⟩
        have hcell : (faceOfArmSlot3 scale cut firstSlot).cell =
            (faceOfArmSlot3 scale cut secondSlot).cell := by
          calc
            (faceOfArmSlot3 scale cut firstSlot).cell = first.face.cell :=
              congrArg Geometry.Face.cell hfirstSlot
            _ = first.source := rfl
            _ = placement.position := Movies.mem_eventsOf_source window
              placement.position placement.tile hfirstGenerated.1
            _ = second.source := (Movies.mem_eventsOf_source window
              placement.position placement.tile hsecondGenerated.1).symm
            _ = second.face.cell := rfl
            _ = (faceOfArmSlot3 scale cut secondSlot).cell :=
              (congrArg Geometry.Face.cell hsecondSlot).symm
        have hsign : firstSlot.1 = secondSlot.1 :=
          armSlot3_sign_eq_of_cell_eq scale cut hcell
        have hdirection : first.direction = second.direction := by
          calc
            first.direction =
                (faceOfArmSlot3 scale cut firstSlot).direction := by
              simpa [Movies.Event.face] using
                (congrArg Geometry.Face.direction hfirstSlot).symm
            _ = ⟨0, firstSlot.1⟩ := rfl
            _ = ⟨0, secondSlot.1⟩ := congrArg (fun sign =>
              (⟨0, sign⟩ : Geometry.Direction 3)) hsign
            _ = (faceOfArmSlot3 scale cut secondSlot).direction := rfl
            _ = second.direction := by
              simpa [Movies.Event.face] using
                congrArg Geometry.Face.direction hsecondSlot
        have heq : first = second :=
          Movies.eventsOf_direction_injective window placement.position
            placement.tile hfirstGenerated.1 hsecondGenerated.1 hdirection
        subst second
        have hnodup := Movies.bondBatch_events_nodup glue final window hbatch
        rw [hevents] at hnodup
        exact (List.nodup_cons.mp hnodup).1 hsecond
      exact ⟨first, by simp [hrest]⟩

/-! ## Covariance under moving the cut

The double-window construction samples two cuts and compares their movies in a
common coordinate frame.  Moving the macroblock cut by `delta` translates the
whole carrier by the scale-aligned vector `m · (delta, 0, 0)`; in particular
the transverse cross, and hence the slot index, is unchanged.  The shift has no
`y` or `z` component, which is exactly why slot normalization is covariant. -/

/-- Moving the macroblock cut by `delta` translates every carrier face by the
corresponding scale-aligned physical vector along the arm. -/
theorem faceOfArmSlot3_add_cut (scale : ℕ+) (cut delta : ℤ)
    (slot : ArmSlot3 scale) :
    faceOfArmSlot3 scale (cut + delta) slot =
      (faceOfArmSlot3 scale cut slot).translate
        (Blocks.scaleVector scale ![delta, 0, 0]) := by
  rcases slot with ⟨sign, cross, offsetY, offsetZ⟩
  apply Geometry.Face.ext
  · ext i
    fin_cases i
    · cases sign <;>
        simp [faceOfArmSlot3, armSlotX, Blocks.scaleVector,
          Geometry.Position.translate]
      all_goals ring
    · simp [faceOfArmSlot3, Blocks.scaleVector, armSlotY3,
        Geometry.Position.translate]
    · simp [faceOfArmSlot3, Blocks.scaleVector, armSlotZ3,
        Geometry.Position.translate]
  · rfl

/-- Pointwise carrier covariance, in the direction used to normalize two
sampled cuts into one coordinate frame. -/
theorem mem_flatArmFaces3_add_cut_iff (scale : ℕ+) (cut delta : ℤ)
    (face : Geometry.Face 3) :
    face.translate (Blocks.scaleVector scale ![delta, 0, 0]) ∈
        flatArmFaces3 scale (cut + delta) ↔
      face ∈ flatArmFaces3 scale cut := by
  constructor
  · intro htranslated
    rcases (mem_flatArmFaces3_iff scale (cut + delta) _).mp htranslated with
      ⟨slot, hslot⟩
    have heq : faceOfArmSlot3 scale cut slot = face := by
      apply Geometry.Face.translate_injective
        (v := Blocks.scaleVector scale ![delta, 0, 0])
      rw [← faceOfArmSlot3_add_cut]
      exact hslot
    exact (mem_flatArmFaces3_iff scale cut face).mpr ⟨slot, heq⟩
  · intro hface
    rcases (mem_flatArmFaces3_iff scale cut face).mp hface with ⟨slot, rfl⟩
    exact (mem_flatArmFaces3_iff scale (cut + delta) _).mpr
      ⟨slot, faceOfArmSlot3_add_cut scale cut delta slot⟩

/-- Slot normalization commutes with a scale-aligned shift of the cut. -/
theorem normalizedArmSlot3_add_cut (scale : ℕ+) (cut delta : ℤ)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    normalizedArmSlot3 scale (cut + delta)
        (face.translate (Blocks.scaleVector scale ![delta, 0, 0])) =
      normalizedArmSlot3 scale cut face := by
  unfold normalizedArmSlot3
  apply congrArg (Fintype.equivFin (ArmSlot3 scale))
  apply faceOfArmSlot3_injective scale (cut + delta)
  rw [faceOfArmSlot3_armSlotOfFace3 scale (cut + delta)
      ((mem_flatArmFaces3_add_cut_iff scale cut delta face).mpr hface),
    faceOfArmSlot3_add_cut,
    faceOfArmSlot3_armSlotOfFace3 scale cut hface]

/-- Event normalization is covariant with the same scale-aligned shift. -/
theorem flatEventCode3_add_cut {Label : Type*}
    (scale : ℕ+) (cut delta : ℤ) {event : Movies.Event 3 Label}
    (hface : event.face ∈ flatArmFaces3 scale cut) :
    flatEventCode3 scale (cut + delta)
        (event.translate (Blocks.scaleVector scale ![delta, 0, 0])) =
      flatEventCode3 scale cut event := by
  apply Prod.ext
  · exact normalizedArmSlot3_add_cut scale cut delta hface
  · rfl

end ThreeD
end Negative
end Tile
