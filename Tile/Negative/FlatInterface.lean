/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.Counting
public import Tile.Blocks.Index
public import Tile.Movies.BondTrace
public import Tile.Witness.T18.Shape
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Finite physical carrier for a flat bottom-arm cut

In two dimensions, face-only clean fuzz around the represented bottom arm can
occupy exactly three macroblock rows: `-4`, `-3`, and `-2`.  A vertical cut
has `m` physical faces in each row and two owner orientations.  The following
finite carrier has therefore exactly `6m` slots.  Later confinement theorems
must prove that every positive window event lies in this carrier; membership
is never inferred from a drawing.
-/

namespace Tile
namespace Negative

open Witness.T18

/-- Owner orientation, one of three macroblock rows, and within-row offset. -/
abbrev ArmSlot2 (scale : ℕ+) :=
  Geometry.AxisSign × Fin 3 × Fin scale

def armSlotRow {scale : ℕ+} (slot : ArmSlot2 scale) : ℤ :=
  ((slot.2.1 : ℕ) : ℤ) - 4

def armSlotY {scale : ℕ+} (slot : ArmSlot2 scale) : ℤ :=
  Blocks.scaleInt scale * armSlotRow slot + ((slot.2.2 : ℕ) : ℤ)

def armSlotX (scale : ℕ+) (cut : ℤ) (sign : Geometry.AxisSign) : ℤ :=
  match sign with
  | .negative => Blocks.scaleInt scale * cut
  | .positive => Blocks.scaleInt scale * cut - 1

/-- The exact oriented physical face represented by one normalized slot. -/
def faceOfArmSlot (scale : ℕ+) (cut : ℤ) (slot : ArmSlot2 scale) :
    Geometry.Face 2 :=
  Geometry.Face.based
    (point (armSlotX scale cut slot.1) (armSlotY slot))
    ⟨0, slot.1⟩

/-- All oriented physical faces in the safe flat-arm carrier. -/
def flatArmFaces (scale : ℕ+) (cut : ℤ) : Finset (Geometry.Face 2) :=
  Finset.univ.image (faceOfArmSlot scale cut)

@[simp]
theorem mem_flatArmFaces_iff (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) :
    face ∈ flatArmFaces scale cut ↔
      ∃ slot : ArmSlot2 scale, faceOfArmSlot scale cut slot = face := by
  simp [flatArmFaces]

/-- The carrier cardinal is bounded by the dimension-generic capacity, which
specializes to `6m`.  Injectivity is unnecessary for the safe bound. -/
theorem card_flatArmFaces_le (scale : ℕ+) (cut : ℤ) :
    (flatArmFaces scale cut).card ≤
      flatArmSlotCapacity 2 (scale : ℕ) := by
  calc
    (flatArmFaces scale cut).card ≤
        (Finset.univ : Finset (ArmSlot2 scale)).card :=
      Finset.card_image_le
    _ = flatArmSlotCapacity 2 (scale : ℕ) := by
      have hsign : Fintype.card Geometry.AxisSign = 2 := by decide
      change Fintype.card (Geometry.AxisSign × Fin 3 × Fin scale) =
        flatArmSlotCapacity 2 (scale : ℕ)
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [hsign]
      simp [flatArmSlotCapacity, transverseCrossBlocks]
      omega

@[simp]
theorem faceOfArmSlot_direction (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    (faceOfArmSlot scale cut slot).direction = ⟨0, slot.1⟩ := rfl

@[simp]
theorem faceOfArmSlot_cell_x (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    (faceOfArmSlot scale cut slot).cell 0 = armSlotX scale cut slot.1 := rfl

@[simp]
theorem faceOfArmSlot_cell_y (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    (faceOfArmSlot scale cut slot).cell 1 = armSlotY slot := rfl

@[simp]
theorem faceOfArmSlot_blockRow (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    Blocks.blockIndex scale (faceOfArmSlot scale cut slot).cell 1 =
      armSlotRow slot := by
  exact (Blocks.ediv_emod_cell scale (armSlotRow slot) slot.2.2).1

/-- The slot coordinates are a genuine indexing of oriented owner faces, not
merely a surjective cardinality bound. -/
theorem faceOfArmSlot_injective (scale : ℕ+) (cut : ℤ) :
    Function.Injective (faceOfArmSlot scale cut) := by
  intro first second hface
  have hsign : first.1 = second.1 := by
    have hdirection := congrArg
      (fun face : Geometry.Face 2 => face.direction.sign) hface
    simpa [faceOfArmSlot] using hdirection
  have hrow : first.2.1 = second.2.1 := by
    apply Fin.ext
    have hblock := congrArg
      (fun face : Geometry.Face 2 =>
        (Blocks.blockIndex scale face.cell) 1) hface
    rw [faceOfArmSlot_blockRow, faceOfArmSlot_blockRow] at hblock
    simp [armSlotRow] at hblock
    omega
  have hoffset : first.2.2 = second.2.2 := by
    apply Fin.ext
    have hy := congrArg (fun face : Geometry.Face 2 => face.cell 1) hface
    rw [faceOfArmSlot_cell_y, faceOfArmSlot_cell_y] at hy
    have hrowValue : armSlotRow first = armSlotRow second := by
      simp [armSlotRow, hrow]
    simp only [armSlotY] at hy
    rw [hrowValue] at hy
    omega
  exact Prod.ext hsign (Prod.ext hrow hoffset)

/-- The abstract slot type has the dimension-correct capacity `6m`. -/
theorem card_armSlot2 (scale : ℕ+) :
    Fintype.card (ArmSlot2 scale) =
      flatArmSlotCapacity 2 (scale : ℕ) := by
  have hsign : Fintype.card Geometry.AxisSign = 2 := by decide
  change Fintype.card (Geometry.AxisSign × Fin 3 × Fin scale) =
    flatArmSlotCapacity 2 (scale : ℕ)
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [hsign]
  simp [flatArmSlotCapacity, transverseCrossBlocks]
  omega

/-- The exact two-dimensional carrier has the advertised `6m` slots. -/
theorem card_flatArmFaces (scale : ℕ+) (cut : ℤ) :
    (flatArmFaces scale cut).card = flatArmSlotCapacity 2 (scale : ℕ) := by
  rw [flatArmFaces, Finset.card_image_of_injective _
    (faceOfArmSlot_injective scale cut)]
  exact card_armSlot2 scale

/-- Coordinate normal form for the flat carrier.  This is the elimination
rule used after classifying an arbitrary boundary face; it avoids choosing a
slot by visual inspection. -/
theorem mem_flatArmFaces_iff_coordinates (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) :
    face ∈ flatArmFaces scale cut ↔
      face.direction.axis = 0 ∧
        face.cell 0 = armSlotX scale cut face.direction.sign ∧
          -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
            Blocks.blockIndex scale face.cell 1 ≤ -2 := by
  constructor
  · intro hface
    rcases (mem_flatArmFaces_iff scale cut face).mp hface with ⟨slot, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    rw [faceOfArmSlot_blockRow]
    simp [armSlotRow]
    omega
  · rintro ⟨haxis, hx, hrowLower, hrowUpper⟩
    let rowValue := Blocks.blockIndex scale face.cell 1 + 4
    have hrowValueNonnegative : 0 ≤ rowValue := by
      simp [rowValue]
      omega
    have hrowValueLt : rowValue < 3 := by
      simp [rowValue]
      omega
    let row : Fin 3 :=
      ⟨Int.toNat rowValue, (Int.toNat_lt hrowValueNonnegative).mpr hrowValueLt⟩
    let offset : Fin scale := Blocks.offset scale face.cell 1
    let slot : ArmSlot2 scale := (face.direction.sign, row, offset)
    have hrow : armSlotRow slot = Blocks.blockIndex scale face.cell 1 := by
      simp [slot, armSlotRow, row, rowValue,
        Int.toNat_of_nonneg hrowValueNonnegative]
    apply (mem_flatArmFaces_iff scale cut face).mpr
    refine ⟨slot, ?_⟩
    apply Geometry.Face.ext
    · ext i
      fin_cases i
      · simpa [slot] using hx.symm
      · have hdecomposition := congrFun
            (Blocks.cellOf_address scale face.cell) 1
        change Blocks.scaleInt scale *
            (Blocks.blockIndex scale face.cell) 1 +
              (((Blocks.offset scale face.cell 1 : Fin scale) : ℕ) : ℤ) =
            face.cell 1 at hdecomposition
        simpa [faceOfArmSlot, armSlotY, slot, offset, hrow] using
          hdecomposition
    · apply Geometry.Direction.ext
      · simpa [slot] using haxis.symm
      · rfl

/-- A flat-arm carrier face is horizontal, so crossing it cannot change the
macroblock row.  This is the arithmetic fact hidden by the visual phrase
"the whole cut stays in the three bottom rows." -/
theorem flatArmFace_neighbor_blockRow_eq (scale : ℕ+) (cut : ℤ)
    {face : Geometry.Face 2} (hface : face ∈ flatArmFaces scale cut) :
    Blocks.blockIndex scale face.neighbor 1 =
      Blocks.blockIndex scale face.cell 1 := by
  have haxis := (mem_flatArmFaces_iff_coordinates scale cut face).mp hface |>.1
  have hcoordinate : face.neighbor 1 = face.cell 1 := by
    simp [Geometry.Face.neighbor, Geometry.Position.translate,
      Geometry.Direction.step, haxis]
  change Int.ediv (face.neighbor 1) (Blocks.scaleInt scale) =
    Int.ediv (face.cell 1) (Blocks.scaleInt scale)
  rw [hcoordinate]

/-- Two slots based at the same physical cell necessarily have the same owner
orientation.  The two orientations live on opposite sides of the cut. -/
theorem armSlot_sign_eq_of_cell_eq (scale : ℕ+) (cut : ℤ)
    {first second : ArmSlot2 scale}
    (hcell : (faceOfArmSlot scale cut first).cell =
      (faceOfArmSlot scale cut second).cell) :
    first.1 = second.1 := by
  have hx := congrFun hcell 0
  cases hfirst : first.1
  all_goals cases hsecond : second.1
  all_goals simp [faceOfArmSlot, armSlotX, hfirst, hsecond] at hx ⊢
  all_goals omega

/-- Recover the unique abstract slot of a carrier face.  The fallback branch
is never used by the confinement theorems. -/
noncomputable def armSlotOfFace (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) : ArmSlot2 scale :=
  if hface : face ∈ flatArmFaces scale cut then
    Classical.choose ((mem_flatArmFaces_iff scale cut face).mp hface)
  else
    (.negative, ⟨0, by omega⟩, ⟨0, scale.pos⟩)

theorem faceOfArmSlot_armSlotOfFace (scale : ℕ+) (cut : ℤ)
    {face : Geometry.Face 2} (hface : face ∈ flatArmFaces scale cut) :
    faceOfArmSlot scale cut (armSlotOfFace scale cut face) = face := by
  simp only [armSlotOfFace, dif_pos hface]
  exact Classical.choose_spec
    ((mem_flatArmFaces_iff scale cut face).mp hface)

/-- Normalize a physical carrier face to a cut-independent finite slot. -/
noncomputable def normalizedArmSlot (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) : Fin (Fintype.card (ArmSlot2 scale)) :=
  Fintype.equivFin (ArmSlot2 scale) (armSlotOfFace scale cut face)

theorem normalizedArmSlot_injective_on (scale : ℕ+) (cut : ℤ)
    {first second : Geometry.Face 2}
    (hfirst : first ∈ flatArmFaces scale cut)
    (hsecond : second ∈ flatArmFaces scale cut)
    (heq : normalizedArmSlot scale cut first =
      normalizedArmSlot scale cut second) :
    first = second := by
  have hslot : armSlotOfFace scale cut first =
      armSlotOfFace scale cut second :=
    (Fintype.equivFin (ArmSlot2 scale)).injective heq
  calc
    first = faceOfArmSlot scale cut (armSlotOfFace scale cut first) :=
      (faceOfArmSlot_armSlotOfFace scale cut hfirst).symm
    _ = faceOfArmSlot scale cut (armSlotOfFace scale cut second) :=
      congrArg (faceOfArmSlot scale cut) hslot
    _ = second := faceOfArmSlot_armSlotOfFace scale cut hsecond

/-- Finite observable carried by one event after normalizing the cut. -/
noncomputable def flatEventCode {Label : Type*} (scale : ℕ+) (cut : ℤ)
    (event : Movies.Event 2 Label) :
    Fin (Fintype.card (ArmSlot2 scale)) × Label :=
  (normalizedArmSlot scale cut event.face, event.label)

/-- On carrier events, the normalized slot and glue recover the complete
oriented event. -/
theorem flatEventCode_injective_on
    {Label : Type*} (scale : ℕ+) (cut : ℤ)
    {first second : Movies.Event 2 Label}
    (hfirst : first.face ∈ flatArmFaces scale cut)
    (hsecond : second.face ∈ flatArmFaces scale cut)
    (heq : flatEventCode scale cut first = flatEventCode scale cut second) :
    first = second := by
  have hface := normalizedArmSlot_injective_on scale cut hfirst hsecond
    (congrArg Prod.fst heq)
  apply Movies.Event.ext
  · simpa [Movies.Event.face] using congrArg Geometry.Face.cell hface
  · simpa [Movies.Event.face] using congrArg Geometry.Face.direction hface
  · exact congrArg Prod.snd heq

/-- A physical placement can meet one flat vertical cut in at most one owner
face.  Consequently every nonempty bonded batch confined to the carrier is a
singleton, which removes the batch-delimiter factor from the 2D movie count.
-/
theorem bondBatch_events_singleton_of_flat
    {Label : Type*} [DecidableEq Label]
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 2 (ATAM.GluePort Label))
    (window : Geometry.Window 2)
    {S : ATAM.System 2 Label} {placement : S.Placement}
    {batch : Movies.Batch 2 Label}
    (hbatch : Movies.bondBatchOf glue final window placement = some batch)
    (hflat : ∀ event ∈ batch.events,
      event.face ∈ flatArmFaces scale cut) :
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
        rcases (mem_flatArmFaces_iff scale cut first.face).mp
            (hflat first hfirstMem) with ⟨firstSlot, hfirstSlot⟩
        rcases (mem_flatArmFaces_iff scale cut second.face).mp
            (hflat second hsecondMem) with ⟨secondSlot, hsecondSlot⟩
        have hcell : (faceOfArmSlot scale cut firstSlot).cell =
            (faceOfArmSlot scale cut secondSlot).cell := by
          calc
            (faceOfArmSlot scale cut firstSlot).cell = first.face.cell :=
              congrArg Geometry.Face.cell hfirstSlot
            _ = first.source := rfl
            _ = placement.position := Movies.mem_eventsOf_source window
              placement.position placement.tile hfirstGenerated.1
            _ = second.source := (Movies.mem_eventsOf_source window
              placement.position placement.tile hsecondGenerated.1).symm
            _ = second.face.cell := rfl
            _ = (faceOfArmSlot scale cut secondSlot).cell :=
              (congrArg Geometry.Face.cell hsecondSlot).symm
        have hsign : firstSlot.1 = secondSlot.1 :=
          armSlot_sign_eq_of_cell_eq scale cut hcell
        have hdirection : first.direction = second.direction := by
          calc
            first.direction = (faceOfArmSlot scale cut firstSlot).direction := by
              simpa [Movies.Event.face] using
                (congrArg Geometry.Face.direction hfirstSlot).symm
            _ = ⟨0, firstSlot.1⟩ := rfl
            _ = ⟨0, secondSlot.1⟩ := congrArg (fun sign =>
              (⟨0, sign⟩ : Geometry.Direction 2)) hsign
            _ = (faceOfArmSlot scale cut secondSlot).direction := rfl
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

/-- Moving the macroblock cut by `delta` translates every carrier face by the
corresponding scale-aligned physical vector. -/
theorem faceOfArmSlot_add_cut (scale : ℕ+) (cut delta : ℤ)
    (slot : ArmSlot2 scale) :
    faceOfArmSlot scale (cut + delta) slot =
      (faceOfArmSlot scale cut slot).translate
        (Blocks.scaleVector scale (point delta 0)) := by
  rcases slot with ⟨sign, row, offset⟩
  apply Geometry.Face.ext
  · ext i
    fin_cases i
    · cases sign <;>
        simp [faceOfArmSlot, armSlotX, Blocks.scaleVector,
          Geometry.Position.translate]
      all_goals ring
    · simp [faceOfArmSlot, Blocks.scaleVector, armSlotY,
        Geometry.Position.translate]
  · rfl

/-- Pointwise carrier covariance, in the direction used to normalize two
sampled cuts into one coordinate frame. -/
theorem mem_flatArmFaces_add_cut_iff (scale : ℕ+) (cut delta : ℤ)
    (face : Geometry.Face 2) :
    face.translate (Blocks.scaleVector scale (point delta 0)) ∈
        flatArmFaces scale (cut + delta) ↔
      face ∈ flatArmFaces scale cut := by
  constructor
  · intro htranslated
    rcases (mem_flatArmFaces_iff scale (cut + delta) _).mp htranslated with
      ⟨slot, hslot⟩
    have heq : faceOfArmSlot scale cut slot = face := by
      apply Geometry.Face.translate_injective
        (v := Blocks.scaleVector scale (point delta 0))
      rw [← faceOfArmSlot_add_cut]
      exact hslot
    exact (mem_flatArmFaces_iff scale cut face).mpr ⟨slot, heq⟩
  · intro hface
    rcases (mem_flatArmFaces_iff scale cut face).mp hface with ⟨slot, rfl⟩
    exact (mem_flatArmFaces_iff scale (cut + delta) _).mpr
      ⟨slot, faceOfArmSlot_add_cut scale cut delta slot⟩

/-- Slot normalization commutes with a scale-aligned shift of the cut. -/
theorem normalizedArmSlot_add_cut (scale : ℕ+) (cut delta : ℤ)
    {face : Geometry.Face 2} (hface : face ∈ flatArmFaces scale cut) :
    normalizedArmSlot scale (cut + delta)
        (face.translate (Blocks.scaleVector scale (point delta 0))) =
      normalizedArmSlot scale cut face := by
  unfold normalizedArmSlot
  apply congrArg (Fintype.equivFin (ArmSlot2 scale))
  apply faceOfArmSlot_injective scale (cut + delta)
  rw [faceOfArmSlot_armSlotOfFace scale (cut + delta)
      ((mem_flatArmFaces_add_cut_iff scale cut delta face).mpr hface),
    faceOfArmSlot_add_cut,
    faceOfArmSlot_armSlotOfFace scale cut hface]

/-- Event normalization is covariant with the same scale-aligned shift. -/
theorem flatEventCode_add_cut {Label : Type*}
    (scale : ℕ+) (cut delta : ℤ) {event : Movies.Event 2 Label}
    (hface : event.face ∈ flatArmFaces scale cut) :
    flatEventCode scale (cut + delta)
        (event.translate (Blocks.scaleVector scale (point delta 0))) =
      flatEventCode scale cut event := by
  apply Prod.ext
  · exact normalizedArmSlot_add_cut scale cut delta hface
  · rfl

end Negative
end Tile
