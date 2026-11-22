/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Encoding.GridLayout

/-!
# The C7 seed supertile: its cells, their coordinates, and their unit steps

Sections 1 to 4 of `Tile/Construction/Seed/Supertile.lean`, unchanged and in
the same namespace: which lattice points the seed occupies, that distinct cells
occupy distinct points, the enumeration of the occupied cells, and which pairs
of cells are one unit step apart.

None of it mentions a tile family, so none of it needs `PlatformSpec`.  It is
split out because the F5 repair places each seed cell by its own boundary
pattern, which means the abstract platform record has to be able to name the
seed's sites and its declared ports -- and those are defined from exactly this
geometry.  With the geometry upstream of the record, that edge exists;
`Tile.Construction.Seed.Supertile` itself keeps everything from section 5 on and imports this.

Moved, not copied.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Supertile

open Tile.ATAM
open Tile.Geometry
open Tile.Construction.Encoding.GridLayout
open Tile.Construction.Encoding.TileSetEncoder (Side4)

variable (n : ℕ)

/-! ## 1. Coordinates of the seed cells -/

variable (n : ℕ)

/-- Half of the block edge, as a natural number. -/
def midNat : ℕ := 4 * sideCols n

/-- The number of cells of one written superside band. -/
def bandLen : ℕ := 4 * entriesPerSide n - 3

@[simp]
theorem midNat_cast : ((midNat n : ℕ) : ℤ) = mid n := by
  simp only [midNat, mid]
  push_cast
  ring

theorem mid_pos : 0 < mid n := by
  have h : 7 ≤ sideCols n := by
    simp only [sideCols, margin]
    omega
  simp only [mid]
  omega

theorem bandLen_le : ((bandLen n : ℕ) : ℤ) ≤ mid n := by
  have h : bandLen n ≤ 4 * sideCols n := by
    simp only [bandLen, sideCols, margin]
    omega
  have := midNat_cast n
  have hc : ((bandLen n : ℕ) : ℤ) ≤ ((4 * sideCols n : ℕ) : ℤ) := by
    exact_mod_cast h
  simp only [midNat] at this
  omega

/-- The index of one placed seed cell. -/
inductive SeedCell (n : ℕ) where
  /-- Cell `k` of the vertical stem, from the centre `k = 0` to the hub `k = 4`. -/
  | stem (k : Fin 5)
  /-- Cell of side `s`'s radial arm at inward depth `k`. -/
  | radial (s : Side4) (k : Fin (midNat n))
  /-- Cell `k` of side `s`'s written superside band. -/
  | band (s : Side4) (k : Fin (bandLen n))
  deriving DecidableEq

/-- The lattice point of a placed seed cell, in absolute coordinates of the
seed block's own frame (the seed block is block `0`, so these are the physical
coordinates).  Band cells have a coordinate equal to `-1` or `2 * mid + 1`,
which is exactly the statement that they lie in a neighbouring block. -/
def seedPos : SeedCell n → Position 3
  | .stem k => pt (mid n) (mid n) ((k : ℕ) : ℤ)
  | .radial .N k => pt (mid n) (2 * mid n - ((k : ℕ) : ℤ)) zStrip
  | .radial .E k => pt (2 * mid n - ((k : ℕ) : ℤ)) (mid n) zStrip
  | .radial .S k => pt (mid n) (((k : ℕ) : ℤ)) zStrip
  | .radial .W k => pt (((k : ℕ) : ℤ)) (mid n) zStrip
  | .band .N k => pt (mid n + ((k : ℕ) : ℤ)) (2 * mid n + 1) zStrip
  | .band .E k => pt (2 * mid n + 1) (mid n - ((k : ℕ) : ℤ)) zStrip
  | .band .S k => pt (mid n - ((k : ℕ) : ℤ)) (-1) zStrip
  | .band .W k => pt (-1) (mid n + ((k : ℕ) : ℤ)) zStrip

/-- The hub: the top of the stem, where the four radial arms meet. -/
def hub : SeedCell n := .stem ⟨4, by omega⟩

@[simp]
theorem seedPos_hub : seedPos n (hub n) = pt (mid n) (mid n) zStrip := rfl

/-- The seed centre: the bottom of the stem. -/
def centre : SeedCell n := .stem ⟨0, by omega⟩

@[simp]
theorem seedPos_centre : seedPos n (centre n) = centerCell n := rfl

/-- A radial arm cell is the block's own frame cell at depth `k`, column
`mid`. -/
theorem seedPos_radial (s : Side4) (k : Fin (midNat n)) :
    seedPos n (.radial s k) = frame n s (mid n) ((k : ℕ) : ℤ) zStrip := by
  have hmid := mid_eq n
  cases s <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [seedPos, frame, pt_apply_zero, pt_apply_one, pt_apply_two] <;>
    omega

/-- A band cell is the frame cell at depth `-1` — one cell outside the block,
i.e. in the neighbouring block's superside row. -/
theorem seedPos_band (s : Side4) (k : Fin (bandLen n)) :
    seedPos n (.band s k)
      = frame n s (mid n + ((k : ℕ) : ℤ)) (-1) zStrip := by
  have hmid := mid_eq n
  cases s <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [seedPos, frame, pt_apply_zero, pt_apply_one, pt_apply_two] <;>
    omega

/-! ## 2. The placed cells are distinct -/

/-- **The seed cells occupy pairwise distinct lattice points.**  The stem is
the only family off the strip plane except at the hub; the four radial arms
meet only at the hub, which is not a radial cell; and the four bands are the
only cells with a coordinate outside `[0, 2 * mid]`. -/
theorem seedPos_injective : Function.Injective (seedPos n) := by
  have hmid := mid_pos n
  have hband := bandLen_le n
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  have h2 := congrFun hab 2
  cases a with
  | stem ka =>
      have hka : (ka : ℕ) < 5 := ka.isLt
      cases b with
      | stem kb =>
          have hkb : (kb : ℕ) < 5 := kb.isLt
          have : (ka : ℕ) = (kb : ℕ) := by
            simp only [seedPos, pt_apply_two] at h2
            omega
          exact congrArg _ (Fin.ext this)
      | radial sb kb =>
          exfalso
          have hkb : (kb : ℕ) < midNat n := kb.isLt
          have hkbc : ((kb : ℕ) : ℤ) < mid n := by
            have := midNat_cast n
            omega
          cases sb <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one, pt_apply_two,
              zStrip] at h0 h1 h2 <;>
            omega
      | band sb kb =>
          exfalso
          have hkb : (kb : ℕ) < bandLen n := kb.isLt
          have hkbc : ((kb : ℕ) : ℤ) < mid n := by
            have : ((kb : ℕ) : ℤ) < ((bandLen n : ℕ) : ℤ) := by exact_mod_cast hkb
            omega
          cases sb <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one, pt_apply_two,
              zStrip] at h0 h1 h2 <;>
            omega
  | radial sa ka =>
      have hka : (ka : ℕ) < midNat n := ka.isLt
      have hkac : ((ka : ℕ) : ℤ) < mid n := by
        have := midNat_cast n
        omega
      have hkan : (0 : ℤ) ≤ ((ka : ℕ) : ℤ) := Int.natCast_nonneg _
      cases b with
      | stem kb =>
          exfalso
          have hkb : (kb : ℕ) < 5 := kb.isLt
          cases sa <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one, pt_apply_two,
              zStrip] at h0 h1 h2 <;>
            omega
      | radial sb kb =>
          have hkb : (kb : ℕ) < midNat n := kb.isLt
          have hkbc : ((kb : ℕ) : ℤ) < mid n := by
            have := midNat_cast n
            omega
          have hkbn : (0 : ℤ) ≤ ((kb : ℕ) : ℤ) := Int.natCast_nonneg _
          cases sa <;> cases sb <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one,
              pt_apply_two] at h0 h1 h2 <;>
            first
              | (exfalso; omega)
              | exact congrArg _ (Fin.ext (by exact_mod_cast (by omega :
                  ((ka : ℕ) : ℤ) = ((kb : ℕ) : ℤ))))
      | band sb kb =>
          exfalso
          have hkb : (kb : ℕ) < bandLen n := kb.isLt
          have hkbc : ((kb : ℕ) : ℤ) < mid n := by
            have : ((kb : ℕ) : ℤ) < ((bandLen n : ℕ) : ℤ) := by exact_mod_cast hkb
            omega
          have hkbn : (0 : ℤ) ≤ ((kb : ℕ) : ℤ) := Int.natCast_nonneg _
          cases sa <;> cases sb <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one,
              pt_apply_two] at h0 h1 h2 <;>
            omega
  | band sa ka =>
      have hka : (ka : ℕ) < bandLen n := ka.isLt
      have hkac : ((ka : ℕ) : ℤ) < mid n := by
        have : ((ka : ℕ) : ℤ) < ((bandLen n : ℕ) : ℤ) := by exact_mod_cast hka
        omega
      have hkan : (0 : ℤ) ≤ ((ka : ℕ) : ℤ) := Int.natCast_nonneg _
      cases b with
      | stem kb =>
          exfalso
          have hkb : (kb : ℕ) < 5 := kb.isLt
          cases sa <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one, pt_apply_two,
              zStrip] at h0 h1 h2 <;>
            omega
      | radial sb kb =>
          exfalso
          have hkb : (kb : ℕ) < midNat n := kb.isLt
          have hkbc : ((kb : ℕ) : ℤ) < mid n := by
            have := midNat_cast n
            omega
          have hkbn : (0 : ℤ) ≤ ((kb : ℕ) : ℤ) := Int.natCast_nonneg _
          cases sa <;> cases sb <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one,
              pt_apply_two] at h0 h1 h2 <;>
            omega
      | band sb kb =>
          have hkb : (kb : ℕ) < bandLen n := kb.isLt
          have hkbc : ((kb : ℕ) : ℤ) < mid n := by
            have : ((kb : ℕ) : ℤ) < ((bandLen n : ℕ) : ℤ) := by exact_mod_cast hkb
            omega
          have hkbn : (0 : ℤ) ≤ ((kb : ℕ) : ℤ) := Int.natCast_nonneg _
          cases sa <;> cases sb <;>
            simp only [seedPos, pt_apply_zero, pt_apply_one,
              pt_apply_two] at h0 h1 h2 <;>
            first
              | (exfalso; omega)
              | exact congrArg _ (Fin.ext (by exact_mod_cast (by omega :
                  ((ka : ℕ) : ℤ) = ((kb : ℕ) : ℤ))))

/-! ## 3. Enumerating the seed cells

The seed writes an output superside only for a side of the target seed tile
that *carries a glue* (paper §4.2.6: "it has one output superside
corresponding to each side of `s` which has a glue").  Which sides those are
is a parameter `present` here; `Tile.Construction.Seed.CompilerC7` instantiates it with the literal
paper condition.  The centre column is always placed.
-/

/-- Every placed seed cell, ignoring which sides are written.  The appends are
nested to the right so that each `List.Nodup.append` step has a single mapped
range on its left. -/
def fullCellList : List (SeedCell n) :=
  (List.finRange 5).map SeedCell.stem ++
  ((List.finRange (midNat n)).map (SeedCell.radial Side4.N) ++
   ((List.finRange (midNat n)).map (SeedCell.radial Side4.E) ++
    ((List.finRange (midNat n)).map (SeedCell.radial Side4.S) ++
     ((List.finRange (midNat n)).map (SeedCell.radial Side4.W) ++
      ((List.finRange (bandLen n)).map (SeedCell.band Side4.N) ++
       ((List.finRange (bandLen n)).map (SeedCell.band Side4.E) ++
        ((List.finRange (bandLen n)).map (SeedCell.band Side4.S) ++
         (List.finRange (bandLen n)).map (SeedCell.band Side4.W))))))))

theorem fullCellList_nodup : (fullCellList n).Nodup := by
  have hs : Function.Injective (SeedCell.stem (n := n)) := by
    intro a b h; injection h
  have hr : ∀ s : Side4, Function.Injective (SeedCell.radial (n := n) s) := by
    intro s a b h; injection h with _ h
  have hb : ∀ s : Side4, Function.Injective (SeedCell.band (n := n) s) := by
    intro s a b h; injection h with _ h
  simp only [fullCellList]
  repeat' apply List.Nodup.append
  all_goals
    first
      | exact (List.nodup_finRange _).map hs
      | exact (List.nodup_finRange _).map (hr _)
      | exact (List.nodup_finRange _).map (hb _)
      | (intro a ha hb2
         clear hs hr hb
         simp only [List.mem_map, List.mem_finRange, true_and] at ha
         obtain ⟨x, rfl⟩ := ha
         simp at hb2)

@[simp]
theorem mem_fullCellList (c : SeedCell n) : c ∈ fullCellList n := by
  cases c with
  | stem k =>
      simp only [fullCellList, List.mem_append, List.mem_map,
        List.mem_finRange, true_and]
      exact Or.inl ⟨k, rfl⟩
  | radial s k =>
      cases s <;>
        (simp only [fullCellList, List.mem_append, List.mem_map,
          List.mem_finRange, true_and]
         tauto)
  | band s k =>
      cases s <;>
        (simp only [fullCellList, List.mem_append, List.mem_map,
          List.mem_finRange, true_and]
         tauto)

/-- Whether a seed cell is actually placed: the centre column always, an arm
and its band only when that side of the target seed tile carries a glue. -/
def sidePresent (present : Side4 → Bool) : SeedCell n → Bool
  | .stem _ => true
  | .radial s _ => present s
  | .band s _ => present s

@[simp]
theorem sidePresent_stem (present : Side4 → Bool) (k : Fin 5) :
    sidePresent n present (.stem k) = true := rfl

/-- The placed seed cells. -/
def cellList (present : Side4 → Bool) : List (SeedCell n) :=
  (fullCellList n).filter (sidePresent n present)

theorem cellList_nodup (present : Side4 → Bool) : (cellList n present).Nodup :=
  (fullCellList_nodup n).filter _

@[simp]
theorem mem_cellList_iff (present : Side4 → Bool) (c : SeedCell n) :
    c ∈ cellList n present ↔ sidePresent n present c = true := by
  simp only [cellList, List.mem_filter, mem_fullCellList, true_and]

/-! ## 4. Unit steps between placed cells

Each step is stated with its *explicit* direction, because the boundary pattern
of § 7 is a function of the direction, and `patternOf_neighbour` has to produce,
for each face the pattern calls internal, the placed cell across exactly that
face.  (The deleted `PlatformSpec.SeedBondSpec` was indexed the same way, for
the same reason.)
-/

set_option linter.unnecessarySeqFocus false in
theorem step_xpos (x y z : ℤ) :
    Position.translate (⟨0, .positive⟩ : Direction 3).step (pt x y z)
      = pt (x + 1) y z := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp [Position.translate_apply, Direction.step,
      AxisSign.coefficient] <;> ring

set_option linter.unnecessarySeqFocus false in
theorem step_xneg (x y z : ℤ) :
    Position.translate (⟨0, .negative⟩ : Direction 3).step (pt x y z)
      = pt (x - 1) y z := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp [Position.translate_apply, Direction.step,
      AxisSign.coefficient] <;> ring

set_option linter.unnecessarySeqFocus false in
theorem step_ypos (x y z : ℤ) :
    Position.translate (⟨1, .positive⟩ : Direction 3).step (pt x y z)
      = pt x (y + 1) z := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp [Position.translate_apply, Direction.step,
      AxisSign.coefficient] <;> ring

set_option linter.unnecessarySeqFocus false in
theorem step_yneg (x y z : ℤ) :
    Position.translate (⟨1, .negative⟩ : Direction 3).step (pt x y z)
      = pt x (y - 1) z := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp [Position.translate_apply, Direction.step,
      AxisSign.coefficient] <;> ring

set_option linter.unnecessarySeqFocus false in
theorem step_zpos (x y z : ℤ) :
    Position.translate (⟨2, .positive⟩ : Direction 3).step (pt x y z)
      = pt x y (z + 1) := by
  refine pos_ext ?_ ?_ ?_ <;>
    simp [Position.translate_apply, Direction.step,
      AxisSign.coefficient] <;> ring

/-- The direction a radial arm of side `s` runs inward. -/
def armDir : Side4 → Direction 3
  | .N => ⟨1, .negative⟩
  | .E => ⟨0, .negative⟩
  | .S => ⟨1, .positive⟩
  | .W => ⟨0, .positive⟩

/-- The direction from an arm's outermost spoke to its band. -/
def junctionDir : Side4 → Direction 3
  | .N => ⟨1, .positive⟩
  | .E => ⟨0, .positive⟩
  | .S => ⟨1, .negative⟩
  | .W => ⟨0, .negative⟩

/-- The direction a written superside band runs. -/
def bandDir : Side4 → Direction 3
  | .N => ⟨0, .positive⟩
  | .E => ⟨1, .negative⟩
  | .S => ⟨0, .negative⟩
  | .W => ⟨1, .positive⟩

theorem armDir_axis (s : Side4) : (armDir s).axis ≠ 2 := by
  cases s <;> decide

theorem junctionDir_axis (s : Side4) : (junctionDir s).axis ≠ 2 := by
  cases s <;> decide

theorem bandDir_axis (s : Side4) : (bandDir s).axis ≠ 2 := by
  cases s <;> decide

/-- The two directions along a side's axis are opposite to each other: a radial
arm runs inward, its junction runs back out. -/
theorem armDir_opposite (s : Side4) : (armDir s).opposite = junctionDir s := by
  cases s <;> rfl

theorem junctionDir_opposite (s : Side4) : (junctionDir s).opposite = armDir s := by
  cases s <;> rfl

/-- Stepping back along the reverse of a step returns to where it started.
Every "the neighbour across this face is that cell" reading of the step lemmas
below goes through this. -/
theorem translate_step_opposite (e : Direction 3) (p : Position 3) :
    Position.translate e.opposite.step (Position.translate e.step p) = p := by
  funext i
  rw [Position.translate_apply, Position.translate_apply,
    Direction.step_opposite]
  simp

set_option linter.unnecessarySeqFocus false in
theorem stem_step (k k' : Fin 5) (h : (k' : ℕ) = (k : ℕ) + 1) :
    seedPos n (.stem k')
      = Position.translate (⟨2, .positive⟩ : Direction 3).step
          (seedPos n (.stem k)) := by
  have hc : ((k' : ℕ) : ℤ) = ((k : ℕ) : ℤ) + 1 := by exact_mod_cast h
  simp only [seedPos, step_zpos]
  refine pos_ext ?_ ?_ ?_ <;>
    simp only [pt_apply_zero, pt_apply_one, pt_apply_two] <;> omega

theorem radial_step (s : Side4) (k k' : Fin (midNat n))
    (h : (k' : ℕ) = (k : ℕ) + 1) :
    seedPos n (.radial s k')
      = Position.translate (armDir s).step (seedPos n (.radial s k)) := by
  have hc : ((k' : ℕ) : ℤ) = ((k : ℕ) : ℤ) + 1 := by exact_mod_cast h
  cases s <;>
    simp only [seedPos, armDir, step_xpos, step_xneg, step_ypos, step_yneg] <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [pt_apply_zero, pt_apply_one, pt_apply_two] <;> omega

theorem radial_hub_step (s : Side4) (k : Fin (midNat n))
    (h : (k : ℕ) + 1 = midNat n) :
    seedPos n (hub n)
      = Position.translate (armDir s).step (seedPos n (.radial s k)) := by
  have hc : ((k : ℕ) : ℤ) + 1 = mid n := by
    have h1 := midNat_cast n
    have h2 : (((k : ℕ) + 1 : ℕ) : ℤ) = ((midNat n : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h2
    omega
  cases s <;>
    simp only [seedPos, hub, armDir, zStrip, step_xpos, step_xneg, step_ypos,
      step_yneg] <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [pt_apply_zero, pt_apply_one, pt_apply_two] <;> omega

theorem junction_step (s : Side4) (k : Fin (midNat n)) (k' : Fin (bandLen n))
    (hk : (k : ℕ) = 0) (hk' : (k' : ℕ) = 0) :
    seedPos n (.band s k')
      = Position.translate (junctionDir s).step (seedPos n (.radial s k)) := by
  have hc : ((k : ℕ) : ℤ) = 0 := by exact_mod_cast hk
  have hc' : ((k' : ℕ) : ℤ) = 0 := by exact_mod_cast hk'
  cases s <;>
    simp only [seedPos, junctionDir, step_xpos, step_xneg, step_ypos,
      step_yneg] <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [pt_apply_zero, pt_apply_one, pt_apply_two] <;> omega

theorem band_step (s : Side4) (k k' : Fin (bandLen n))
    (h : (k' : ℕ) = (k : ℕ) + 1) :
    seedPos n (.band s k')
      = Position.translate (bandDir s).step (seedPos n (.band s k)) := by
  have hc : ((k' : ℕ) : ℤ) = ((k : ℕ) : ℤ) + 1 := by exact_mod_cast h
  cases s <;>
    simp only [seedPos, bandDir, step_xpos, step_xneg, step_ypos,
      step_yneg] <;>
    (refine pos_ext ?_ ?_ ?_) <;>
    simp only [pt_apply_zero, pt_apply_one, pt_apply_two] <;> omega

/-! ## 5. The boundary pattern of a placed cell

ERRATA F5's defect was that the seed placed one and the same tile at every stem
and arm cell, so the tile at the top of the stem showed the same upward glue as
the tile below it and the column extended forever.  The repair is to place at
each cell a tile indexed by *which of its six faces face another placed cell*:
a terminal cell is blank on its outward faces, so nothing can extend it.

`patternOf` is that index.  `patternOf_neighbour` is the fact that makes it a
repair rather than a relabelling: a face this pattern calls internal really
does have a placed cell across it.  Contrapositively, every face pointing at an
empty cell is blank, which is what the refuted interface could not say.

The pattern never takes the value `2`, an outward socket: the seed the compiler
emits declares no open port.  Where a platform's seed hands off to its growth
machinery is `PlatformSpec.seedPorts`, and wiring that into the emitted seed is
a separate step -- see the note in `Tile/Construction/Seed/Supertile.lean`.
-/

theorem midNat_pos : 0 < midNat n := by
  simp only [midNat, sideCols, margin]
  omega

/-- The hub's four horizontal faces: internal exactly at the sides whose radial
arm is placed. -/
def hubFace (present : Side4 → Bool) (e : Direction 3) : Fin 3 :=
  if e = junctionDir .N then (if present .N then 1 else 0)
  else if e = junctionDir .E then (if present .E then 1 else 0)
  else if e = junctionDir .S then (if present .S then 1 else 0)
  else if e = junctionDir .W then (if present .W then 1 else 0)
  else 0

theorem hubFace_junction {present : Side4 → Bool} {s : Side4}
    (hs : present s = true) : hubFace present (junctionDir s) = 1 := by
  cases s <;> simp [hubFace, junctionDir, hs]

/-- Only a present side's junction direction is internal at the hub. -/
theorem hubFace_eq_one {present : Side4 → Bool} {e : Direction 3}
    (h : hubFace present e = 1) :
    ∃ s : Side4, present s = true ∧ e = junctionDir s := by
  unfold hubFace at h
  split_ifs at h with h1 hp1 h2 hp2 h3 hp3 h4 hp4
  · exact ⟨.N, hp1, h1⟩
  · exact absurd h (by decide)
  · exact ⟨.E, hp2, h2⟩
  · exact absurd h (by decide)
  · exact ⟨.S, hp3, h3⟩
  · exact absurd h (by decide)
  · exact ⟨.W, hp4, h4⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem hubFace_ne_two (present : Side4 → Bool) (e : Direction 3) :
    hubFace present e ≠ 2 := by
  unfold hubFace
  split_ifs <;> decide

/-- **The boundary pattern of a placed seed cell**: `1` on each face across
which another placed cell sits, `0` elsewhere. -/
def patternOf (present : Side4 → Bool) : SeedCell n → Direction 3 → Fin 3
  | .stem k, e =>
      if e = (⟨2, .positive⟩ : Direction 3) then (if (k : ℕ) = 4 then 0 else 1)
      else if e = (⟨2, .negative⟩ : Direction 3) then
        (if (k : ℕ) = 0 then 0 else 1)
      else if (k : ℕ) = 4 then hubFace present e else 0
  | .radial s k, e =>
      if e = armDir s then 1
      else if e = junctionDir s then
        (if (k : ℕ) = 0 ∧ bandLen n = 0 then 0 else 1)
      else 0
  | .band s k, e =>
      if e = bandDir s then (if (k : ℕ) + 1 = bandLen n then 0 else 1)
      else if e = (bandDir s).opposite then (if (k : ℕ) = 0 then 0 else 1)
      else if e = armDir s then (if (k : ℕ) = 0 then 1 else 0)
      else 0

/-- The pattern never opens a socket: the emitted seed declares no port. -/
theorem patternOf_ne_two (present : Side4 → Bool) (c : SeedCell n)
    (e : Direction 3) : patternOf n present c e ≠ 2 := by
  cases c <;> simp only [patternOf] <;> split_ifs <;>
    first
      | decide
      | exact hubFace_ne_two present e

variable (present : Side4 → Bool)

/-- Every stem cell but the hub continues upward. -/
theorem patternOf_stem_up {k : Fin 5} (h : (k : ℕ) ≠ 4) :
    patternOf n present (.stem k) ⟨2, .positive⟩ = 1 := by
  simp [patternOf, h]

/-- Every stem cell but the centre continues downward. -/
theorem patternOf_stem_down {k : Fin 5} (h : (k : ℕ) ≠ 0) :
    patternOf n present (.stem k) ⟨2, .negative⟩ = 1 := by
  simp [patternOf, h]

/-- **A stem cell below the hub is blank sideways.**  The stem is a column: the
only faces it declares are the two vertical ones, so nothing grows out of its
side.  This is the equation the refuted `SeedBondSpec.arm` clause makes false.
-/
theorem patternOf_stem_horiz {k : Fin 5} (h : (k : ℕ) ≠ 4) {e : Direction 3}
    (he : e.axis ≠ 2) : patternOf n present (.stem k) e = 0 := by
  have h2 : e ≠ (⟨2, .positive⟩ : Direction 3) := fun hh => he (by rw [hh])
  have h3 : e ≠ (⟨2, .negative⟩ : Direction 3) := fun hh => he (by rw [hh])
  simp [patternOf, h, h2, h3]

/-- **The hub is blank straight up.**  This single equation is what the spoke
tower needed and cannot have. -/
theorem patternOf_hub_up : patternOf n present (hub n) ⟨2, .positive⟩ = 0 := by
  simp [patternOf, hub]

theorem patternOf_hub {s : Side4} (hs : present s = true) :
    patternOf n present (hub n) (junctionDir s) = 1 := by
  have h : patternOf n present (hub n) (junctionDir s)
      = hubFace present (junctionDir s) := by
    cases s <;> simp [patternOf, hub, junctionDir]
  rw [h, hubFace_junction hs]

theorem patternOf_radial_arm (s : Side4) (k : Fin (midNat n)) :
    patternOf n present (.radial s k) (armDir s) = 1 := by
  simp [patternOf]

theorem patternOf_radial_junction {s : Side4} {k : Fin (midNat n)}
    (h : ¬((k : ℕ) = 0 ∧ bandLen n = 0)) :
    patternOf n present (.radial s k) (junctionDir s) = 1 := by
  cases s <;> simp [patternOf, armDir, junctionDir, h]

theorem patternOf_band_next {s : Side4} {k : Fin (bandLen n)}
    (h : (k : ℕ) + 1 ≠ bandLen n) :
    patternOf n present (.band s k) (bandDir s) = 1 := by
  simp [patternOf, h]

theorem patternOf_band_prev {s : Side4} {k : Fin (bandLen n)} (h : (k : ℕ) ≠ 0) :
    patternOf n present (.band s k) (bandDir s).opposite = 1 := by
  cases s <;> simp [patternOf, bandDir, Direction.opposite, AxisSign.opposite, h]

theorem patternOf_band_junction {s : Side4} {k : Fin (bandLen n)}
    (h : (k : ℕ) = 0) :
    patternOf n present (.band s k) (armDir s) = 1 := by
  cases s <;> simp [patternOf, armDir, bandDir, Direction.opposite, AxisSign.opposite, h]

/-- The band's data face -- the one the marked tiles reserve -- is never
structural. -/
theorem patternOf_band_up (s : Side4) (k : Fin (bandLen n)) :
    patternOf n present (.band s k) ⟨2, .positive⟩ = 0 := by
  cases s <;> simp [patternOf, armDir, bandDir, Direction.opposite, AxisSign.opposite]

/-- **A band cell is blank across the band.**  Its structural faces are the two
that run along the band and, at the inner end, the one back to its arm; the face
pointing away from the block is blank, so a band cannot spread sideways. -/
theorem patternOf_band_out {s : Side4} {k : Fin (bandLen n)} :
    patternOf n present (.band s k) (junctionDir s) = 0 := by
  cases s <;>
    simp [patternOf, armDir, bandDir, junctionDir, Direction.opposite,
      AxisSign.opposite]

/-! ### Which cells are the centre -/

theorem stem_ne_centre {k : Fin 5} (h : (k : ℕ) ≠ 0) :
    (SeedCell.stem k : SeedCell n) ≠ centre n := by
  intro hh
  exact h (congrArg Fin.val (SeedCell.stem.inj hh))

theorem radial_ne_centre (s : Side4) (k : Fin (midNat n)) :
    (SeedCell.radial s k : SeedCell n) ≠ centre n := by
  simp [centre]

theorem band_ne_centre (s : Side4) (k : Fin (bandLen n)) :
    (SeedCell.band s k : SeedCell n) ≠ centre n := by
  simp [centre]

theorem hub_ne_centre : hub n ≠ centre n := stem_ne_centre n (by decide)

/-- **A face this pattern calls internal really does have a placed cell across
it.**  Every other face of a placed cell is `0`, so the tile placed there is
blank on it and nothing can attach: the seed is sealed by construction. -/
theorem patternOf_neighbour {present : Side4 → Bool} {c : SeedCell n}
    (hc : sidePresent n present c = true) {e : Direction 3}
    (h : patternOf n present c e = 1) :
    ∃ d : SeedCell n, sidePresent n present d = true ∧
      seedPos n d = Position.translate e.step (seedPos n c) := by
  have hopp : (⟨2, .negative⟩ : Direction 3)
      = (⟨2, .positive⟩ : Direction 3).opposite := rfl
  cases c with
  | stem k =>
      have hk := k.isLt
      simp only [patternOf] at h
      split_ifs at h with h1 hk4 h2 hk0 hk4'
      · exact absurd h (by decide)
      · subst h1
        exact ⟨.stem ⟨(k : ℕ) + 1, by omega⟩, rfl, stem_step n k _ rfl⟩
      · exact absurd h (by decide)
      · subst h2
        refine ⟨.stem ⟨(k : ℕ) - 1, by omega⟩, rfl, ?_⟩
        have hs := stem_step n ⟨(k : ℕ) - 1, by omega⟩ k
          (by change (k : ℕ) = (k : ℕ) - 1 + 1; omega)
        rw [hs, hopp, translate_step_opposite]
      · obtain ⟨s, hs, rfl⟩ := hubFace_eq_one h
        have hmid := midNat_pos n
        refine ⟨.radial s ⟨midNat n - 1, by omega⟩, hs, ?_⟩
        have hkeq : (SeedCell.stem k : SeedCell n) = hub n :=
          congrArg _ (Fin.ext hk4')
        have hhub := radial_hub_step n s ⟨midNat n - 1, by omega⟩
          (by change midNat n - 1 + 1 = midNat n; omega)
        rw [hkeq, hhub, ← armDir_opposite s, translate_step_opposite]
      · exact absurd h (by decide)
  | radial s k =>
      have hk := k.isLt
      simp only [patternOf] at h
      split_ifs at h with h1 h2 h3
      · subst h1
        by_cases hlt : (k : ℕ) + 1 < midNat n
        · exact ⟨.radial s ⟨(k : ℕ) + 1, hlt⟩, hc, radial_step n s k _ rfl⟩
        · exact ⟨hub n, rfl, radial_hub_step n s k (by omega)⟩
      · exact absurd h (by decide)
      · subst h2
        by_cases hk0 : (k : ℕ) = 0
        · have hbl : 0 < bandLen n := by
            rcases Nat.eq_zero_or_pos (bandLen n) with hb | hb
            · exact absurd ⟨hk0, hb⟩ h3
            · exact hb
          exact ⟨.band s ⟨0, hbl⟩, hc, junction_step n s k ⟨0, hbl⟩ hk0 rfl⟩
        · refine ⟨.radial s ⟨(k : ℕ) - 1, by omega⟩, hc, ?_⟩
          have hs := radial_step n s ⟨(k : ℕ) - 1, by omega⟩ k
            (by change (k : ℕ) = (k : ℕ) - 1 + 1; omega)
          rw [hs, ← armDir_opposite s, translate_step_opposite]
      · exact absurd h (by decide)
  | band s k =>
      have hk := k.isLt
      have hmid := midNat_pos n
      simp only [patternOf] at h
      split_ifs at h with h1 h2 h3 h4 h5 h6
      · exact absurd h (by decide)
      · subst h1
        exact ⟨.band s ⟨(k : ℕ) + 1, by omega⟩, hc, band_step n s k _ rfl⟩
      · exact absurd h (by decide)
      · subst h3
        refine ⟨.band s ⟨(k : ℕ) - 1, by omega⟩, hc, ?_⟩
        have hs := band_step n s ⟨(k : ℕ) - 1, by omega⟩ k
          (by change (k : ℕ) = (k : ℕ) - 1 + 1; omega)
        rw [hs, translate_step_opposite]
      · subst h5
        refine ⟨.radial s ⟨0, hmid⟩, hc, ?_⟩
        have hs := junction_step n s ⟨0, hmid⟩ k rfl h6
        rw [hs, ← junctionDir_opposite s, translate_step_opposite]
      · exact absurd h (by decide)
      · exact absurd h (by decide)

/-! ### Closed forms of the pattern

A cell's pattern depends on the cell only through a bounded amount of data:
which sides are written (at the hub), whether the cell sits at an end of its
own run, and which side it belongs to.  Spelling that out is what keeps the
emitted seed primitive recursive --
`archive/pre-prune-20261102:Tile/Section4/Paper/CompilerC7Computable.lean` computes the tile
identity from exactly these finitely many cases. -/

/-- The stem base: a column of one, open upward only. -/
def stemBasePattern : Direction 3 → Fin 3 := fun e =>
  if e = (⟨2, .positive⟩ : Direction 3) then 1 else 0

/-- A stem cell strictly between the base and the hub. -/
def stemMidPattern : Direction 3 → Fin 3 := fun e =>
  if e = (⟨2, .positive⟩ : Direction 3) then 1
  else if e = (⟨2, .negative⟩ : Direction 3) then 1 else 0

/-- The four presence bits, read back as a side predicate. -/
def sideOfBools (a b c d : Bool) : Side4 → Bool
  | .N => a
  | .E => b
  | .S => c
  | .W => d

theorem sideOfBools_eq (present : Side4 → Bool) :
    sideOfBools (present .N) (present .E) (present .S) (present .W) = present := by
  funext s
  cases s <;> rfl

/-- The hub: closed upward, open down the stem, open along each written arm. -/
def hubPattern (a b c d : Bool) : Direction 3 → Fin 3 := fun e =>
  if e = (⟨2, .positive⟩ : Direction 3) then 0
  else if e = (⟨2, .negative⟩ : Direction 3) then 1
  else hubFace (sideOfBools a b c d) e

/-- A radial arm cell: open both ways along its own axis, unless it is the
outermost cell of a side that carries no band at all. -/
def radialPattern (s : Side4) (isolated : Bool) : Direction 3 → Fin 3 := fun e =>
  if e = armDir s then 1
  else if e = junctionDir s then (if isolated then 0 else 1)
  else 0

/-- A band cell: open along the band except at its two ends, and open back at
the arm exactly at the junction cell. -/
def bandPattern (s : Side4) (last first : Bool) : Direction 3 → Fin 3 := fun e =>
  if e = bandDir s then (if last then 0 else 1)
  else if e = (bandDir s).opposite then (if first then 0 else 1)
  else if e = armDir s then (if first then 1 else 0)
  else 0

theorem patternOf_stem_hub (present : Side4 → Bool) :
    patternOf n present (hub n)
      = hubPattern (present .N) (present .E) (present .S) (present .W) := by
  funext e
  simp only [hubPattern, sideOfBools_eq]
  show patternOf n present (.stem ⟨4, by omega⟩) e = _
  simp only [patternOf]
  by_cases hu : e = (⟨2, .positive⟩ : Direction 3)
  · simp [hu]
  · by_cases hd : e = (⟨2, .negative⟩ : Direction 3)
    · simp [hu, hd]
    · simp [hu, hd]

theorem patternOf_stem_base (present : Side4 → Bool) {k : Fin 5}
    (h : (k : ℕ) = 0) : patternOf n present (.stem k) = stemBasePattern := by
  funext e
  simp only [patternOf, stemBasePattern]
  by_cases hu : e = (⟨2, .positive⟩ : Direction 3)
  · simp [hu, h]
  · by_cases hd : e = (⟨2, .negative⟩ : Direction 3)
    · simp [hu, hd, h]
    · simp [hu, hd, h]

theorem patternOf_stem_mid (present : Side4 → Bool) {k : Fin 5}
    (h0 : (k : ℕ) ≠ 0) (h4 : (k : ℕ) ≠ 4) :
    patternOf n present (.stem k) = stemMidPattern := by
  funext e
  simp only [patternOf, stemMidPattern]
  by_cases hu : e = (⟨2, .positive⟩ : Direction 3)
  · simp [hu, h0, h4]
  · by_cases hd : e = (⟨2, .negative⟩ : Direction 3)
    · simp [hu, hd, h0, h4]
    · simp [hu, hd, h0, h4]

theorem patternOf_radial_eq (present : Side4 → Bool) (s : Side4)
    (k : Fin (midNat n)) :
    patternOf n present (.radial s k)
      = radialPattern s (decide ((k : ℕ) = 0 ∧ bandLen n = 0)) := by
  funext e
  simp only [patternOf, radialPattern]
  by_cases ha : e = armDir s
  · simp [ha]
  · by_cases hj : e = junctionDir s
    · by_cases hi : (k : ℕ) = 0 ∧ bandLen n = 0 <;> simp [ha, hj, hi]
    · simp [ha, hj]

theorem patternOf_band_eq (present : Side4 → Bool) (s : Side4)
    (k : Fin (bandLen n)) :
    patternOf n present (.band s k)
      = bandPattern s (decide ((k : ℕ) + 1 = bandLen n)) (decide ((k : ℕ) = 0)) := by
  funext e
  simp only [patternOf, bandPattern]
  by_cases hb : e = bandDir s
  · by_cases hl : (k : ℕ) + 1 = bandLen n <;> simp [hb, hl]
  · by_cases ho : e = (bandDir s).opposite
    · by_cases hf : (k : ℕ) = 0 <;> simp [hb, ho, hf]
    · by_cases ha : e = armDir s
      · by_cases hf : (k : ℕ) = 0 <;> simp [hb, ho, ha, hf]
      · simp [hb, ho, ha]


end Tile.Construction.Seed.Supertile
