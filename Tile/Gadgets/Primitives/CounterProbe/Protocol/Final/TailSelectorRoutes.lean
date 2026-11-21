/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.TailPhaseSelectors

/-!
# Routes that build the sparse final-tail selectors

The sparse period-twenty tail needs three geometric deposits before a future
tail may run: one receipt-turn selector per ordinary writer, one phase-zero
turn selector per writer block, and the lane-one forward selector at the true
tail endpoint.  This file gives corrected finite routes through those cells.

The three routes are purely geometric.  They carry no tile roles or glues and
make no claim about assembly order, vacancy, or attachment uniqueness.  Those
remain obligations of the final writer inventory and its frame certificate.
The receipt-selector detour and selector mast have the same endpoints as the
writer edges they replace, so a later final-owned writer path can splice them
without importing the legacy writer atlas.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Translation of local route coordinates -/

/-- Translation from one writer column's local coordinates to its global
position in pass `plane`. -/
def finalSelectorRouteShift (plane : ℤ) (column : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (20 * (column : ℤ)) plane 0

/-- Place a local selector-route cell in writer column `column`. -/
def finalPlaceSelectorRouteCell (plane : ℤ) (column : ℕ)
    (p : Tile.Geometry.Position 3) : Tile.Geometry.Position 3 :=
  Tile.Geometry.Position.translate (finalSelectorRouteShift plane column) p

/-- Place every cell of a local route in one writer column. -/
def finalPlaceSelectorRoute (plane : ℤ) (column : ℕ)
    (route : List (Tile.Geometry.Position 3)) :
    List (Tile.Geometry.Position 3) :=
  route.map (finalPlaceSelectorRouteCell plane column)

/-- Placement adds the column and pass offsets coordinatewise. -/
@[simp]
theorem finalPlaceSelectorRouteCell_finalPt (plane x y z : ℤ) (column : ℕ) :
    finalPlaceSelectorRouteCell plane column (finalPt x y z) =
      finalPt (20 * (column : ℤ) + x) (plane + y) z := by
  ext i
  fin_cases i <;>
    simp [finalPlaceSelectorRouteCell, finalSelectorRouteShift, finalPt,
      Tile.Geometry.Position.translate]

/-- Placing a route preserves distinctness of its cells. -/
theorem finalPlaceSelectorRoute_nodup {plane : ℤ} {column : ℕ}
    {route : List (Tile.Geometry.Position 3)} (h : route.Nodup) :
    (finalPlaceSelectorRoute plane column route).Nodup := by
  exact h.map (Tile.Geometry.Position.translate_injective _)

/-- Placing a route preserves every cubic-grid adjacency in its chain. -/
theorem finalPlaceSelectorRoute_isChain {plane : ℤ} {column : ℕ}
    {route : List (Tile.Geometry.Position 3)}
    (h : List.IsChain Tile.Geometry.Adjacent route) :
    List.IsChain Tile.Geometry.Adjacent
      (finalPlaceSelectorRoute plane column route) := by
  rw [finalPlaceSelectorRoute, List.isChain_map]
  exact h.imp fun _ _ adjacent =>
    (Tile.Geometry.Adjacent.translate_iff _ _ _).mpr adjacent

/-- In fixed dimension three, grid adjacency has a finite decision procedure. -/
private instance finalAdjacentDecidable
    (p q : Tile.Geometry.Position 3) : Decidable (Tile.Geometry.Adjacent p q) := by
  unfold Tile.Geometry.Adjacent
  infer_instance

/-- A cell is separated from every cell in a finite list. -/
def finalNotAdjacentTo (first : Tile.Geometry.Position 3) :
    List (Tile.Geometry.Position 3) → Prop
  | [] => True
  | later :: rest =>
      ¬ Tile.Geometry.Adjacent first later ∧ finalNotAdjacentTo first rest

/-- Separation from a finite list is decidable in the cubic grid. -/
private instance finalNotAdjacentToDecidable
    (first : Tile.Geometry.Position 3)
    (route : List (Tile.Geometry.Position 3)) :
    Decidable (finalNotAdjacentTo first route) := by
  induction route with
  | nil => exact isTrue trivial
  | cons later rest ih =>
      rw [finalNotAdjacentTo]
      letI := ih
      infer_instance

/-- A route is chord-free when no cell is adjacent to a later cell after the
immediate successor.  Consecutive adjacencies remain available to `IsChain`. -/
def finalRouteChordFree : List (Tile.Geometry.Position 3) → Prop
  | [] => True
  | [_] => True
  | first :: second :: rest =>
      finalNotAdjacentTo first rest ∧ finalRouteChordFree (second :: rest)

/-- Chord-freedom of a finite route is decidable. -/
private instance finalRouteChordFreeDecidable
    (route : List (Tile.Geometry.Position 3)) :
    Decidable (finalRouteChordFree route) := by
  induction route with
  | nil => exact isTrue trivial
  | cons first tail ih =>
      cases tail with
      | nil => exact isTrue trivial
      | cons second rest =>
          rw [finalRouteChordFree]
          letI := ih
          infer_instance

/-- Translation preserves separation from every cell in a finite list. -/
theorem finalNotAdjacentTo_map_translate
    (shift first : Tile.Geometry.Position 3)
    {route : List (Tile.Geometry.Position 3)}
    (h : finalNotAdjacentTo first route) :
    finalNotAdjacentTo (Tile.Geometry.Position.translate shift first)
      (route.map (Tile.Geometry.Position.translate shift)) := by
  induction route with
  | nil => trivial
  | cons later rest ih =>
      change (¬ Tile.Geometry.Adjacent first later) ∧
          finalNotAdjacentTo first rest at h
      change (¬ Tile.Geometry.Adjacent
          (Tile.Geometry.Position.translate shift first)
          (Tile.Geometry.Position.translate shift later)) ∧
        finalNotAdjacentTo (Tile.Geometry.Position.translate shift first)
          (rest.map (Tile.Geometry.Position.translate shift))
      refine ⟨?_, ih h.2⟩
      intro adjacent
      exact h.1 ((Tile.Geometry.Adjacent.translate_iff _ _ _).mp adjacent)

/-- Translation preserves the absence of nonconsecutive grid contacts. -/
theorem finalRouteChordFree_map_translate
    (shift : Tile.Geometry.Position 3)
    {route : List (Tile.Geometry.Position 3)}
    (h : finalRouteChordFree route) :
    finalRouteChordFree
      (route.map (Tile.Geometry.Position.translate shift)) := by
  induction route with
  | nil => trivial
  | cons first tail ih =>
      cases tail with
      | nil => trivial
      | cons second rest =>
          change finalNotAdjacentTo first rest ∧
              finalRouteChordFree (second :: rest) at h
          change finalNotAdjacentTo
              (Tile.Geometry.Position.translate shift first)
                (rest.map (Tile.Geometry.Position.translate shift)) ∧
              finalRouteChordFree
                (Tile.Geometry.Position.translate shift second ::
                  rest.map (Tile.Geometry.Position.translate shift))
          exact ⟨finalNotAdjacentTo_map_translate _ _ h.1, ih h.2⟩

/-- Placing a local chord-free route preserves chord-freedom. -/
theorem finalPlaceSelectorRoute_chordFree {plane : ℤ} {column : ℕ}
    {route : List (Tile.Geometry.Position 3)}
    (h : finalRouteChordFree route) :
    finalRouteChordFree (finalPlaceSelectorRoute plane column route) :=
  finalRouteChordFree_map_translate _ h

/-- A route has only its endpoint chord when deleting either endpoint leaves
a chord-free route and the two endpoints themselves are adjacent. -/
def finalRouteOnlyEndpointChord (route : List (Tile.Geometry.Position 3)) : Prop :=
  finalRouteChordFree route.dropLast ∧
  finalRouteChordFree route.tail ∧
  match route.head?, route.getLast? with
  | some first, some last => Tile.Geometry.Adjacent first last
  | _, _ => False

/-- The endpoint-chord condition is decidable for every finite cubic route. -/
private instance finalRouteOnlyEndpointChordDecidable
    (route : List (Tile.Geometry.Position 3)) :
    Decidable (finalRouteOnlyEndpointChord route) := by
  unfold finalRouteOnlyEndpointChord
  cases hfirst : route.head? with
  | none =>
      infer_instance
  | some first =>
      cases hlast : route.getLast? with
      | none =>
          infer_instance
      | some last =>
          infer_instance

/-! The proposition-valued decision procedure above is convenient for short
routes, but its nested function-valued adjacency reductions become expensive
on the longer selector mast.  The following transparent coordinate checks are
equivalent certificates with a much smaller kernel reduction footprint. -/

/-- Coordinate triple of a function-valued cubic-grid position. -/
def finalPositionCoordinate (p : Tile.Geometry.Position 3) : ℤ × ℤ × ℤ :=
  (p 0, p 1, p 2)

/-- Coordinate normalization of a finite cubic-grid route. -/
def finalPositionCoordinates (route : List (Tile.Geometry.Position 3)) :
    List (ℤ × ℤ × ℤ) :=
  route.map finalPositionCoordinate

/-- Coordinate normalization is injective in dimension three. -/
theorem finalPositionCoordinate_injective :
    Function.Injective finalPositionCoordinate := by
  intro p q equality
  funext i
  fin_cases i
  · exact congrArg (fun t => t.1) equality
  · exact congrArg (fun t => t.2.1) equality
  · exact congrArg (fun t => t.2.2) equality

/-- Transparent Boolean no-repetition check for a finite coordinate list. -/
def finalListNodupCheck [BEq α] : List α → Bool
  | [] => true
  | first :: rest => (!rest.contains first) && finalListNodupCheck rest

/-- The Boolean no-repetition check is equivalent to `List.Nodup`. -/
theorem finalListNodupCheck_eq_true_iff
    {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    finalListNodupCheck xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [finalListNodupCheck]
  | cons first rest ih => simp [finalListNodupCheck, ih]

/-- A successful coordinate check proves that the original route is simple. -/
theorem finalNodup_of_map_nodup (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons first rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h ⊢
      refine ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 (List.mem_map.mpr ⟨first, hmem, rfl⟩)

/-- A successful coordinate check proves that the original route is simple. -/
theorem finalNodup_of_coordinate_check
    (route : List (Tile.Geometry.Position 3))
    (h : finalListNodupCheck (finalPositionCoordinates route) = true) :
    route.Nodup := by
  have hmap := (finalListNodupCheck_eq_true_iff _).mp h
  exact finalNodup_of_map_nodup finalPositionCoordinate hmap

/-- Boolean coordinate test for one cubic-grid adjacency. -/
def finalAdjacentCheck (p q : Tile.Geometry.Position 3) : Bool :=
  decide (
    (q 0 = p 0 + 1 ∧ q 1 = p 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 - 1 ∧ q 1 = p 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 ∧ q 1 = p 1 + 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 ∧ q 1 = p 1 - 1 ∧ q 2 = p 2) ∨
    (q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 = p 2 + 1) ∨
    (q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 = p 2 - 1))

/-- The coordinate test recognizes exactly cubic-grid adjacency. -/
theorem finalAdjacentCheck_eq_true_iff (p q : Tile.Geometry.Position 3) :
    finalAdjacentCheck p q = true ↔ Tile.Geometry.Adjacent p q := by
  rw [finalAdjacentCheck, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h | h | h | h | h | h
    · refine ⟨finalEast, ?_⟩
      funext i
      fin_cases i <;>
        simp [Tile.Geometry.Position.translate, finalEast,
          Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient] <;>
        omega
    · refine ⟨finalWest, ?_⟩
      funext i
      fin_cases i <;>
        simp [Tile.Geometry.Position.translate, finalWest,
          Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient] <;>
        omega
    · refine ⟨finalOutward, ?_⟩
      funext i
      fin_cases i <;>
        simp [Tile.Geometry.Position.translate, finalOutward,
          Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient] <;>
        omega
    · refine ⟨finalInward, ?_⟩
      funext i
      fin_cases i <;>
        simp [Tile.Geometry.Position.translate, finalInward,
          Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient] <;>
        omega
    · refine ⟨finalUp, ?_⟩
      funext i
      fin_cases i <;>
        simp [Tile.Geometry.Position.translate, finalUp,
          Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient] <;>
        omega
    · refine ⟨finalDown, ?_⟩
      funext i
      fin_cases i <;>
        simp [Tile.Geometry.Position.translate, finalDown,
          Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient] <;>
        omega
  · exact finalAdjacent_coordinate_cases

/-- A failed coordinate test is exactly nonadjacency. -/
theorem finalAdjacentCheck_eq_false_iff (p q : Tile.Geometry.Position 3) :
    finalAdjacentCheck p q = false ↔ ¬ Tile.Geometry.Adjacent p q := by
  constructor
  · intro hfalse adjacent
    have htrue := (finalAdjacentCheck_eq_true_iff p q).mpr adjacent
    simp [hfalse] at htrue
  · intro notAdjacent
    cases hcheck : finalAdjacentCheck p q with
    | false => rfl
    | true =>
        exact False.elim
          (notAdjacent ((finalAdjacentCheck_eq_true_iff p q).mp hcheck))

/-- Boolean certificate that one cell is separated from a finite list. -/
def finalNotAdjacentCheck (first : Tile.Geometry.Position 3) :
    List (Tile.Geometry.Position 3) → Bool
  | [] => true
  | later :: rest =>
      (!finalAdjacentCheck first later) && finalNotAdjacentCheck first rest

/-- The finite separation certificate is exact. -/
theorem finalNotAdjacentCheck_eq_true_iff (first : Tile.Geometry.Position 3)
    (route : List (Tile.Geometry.Position 3)) :
    finalNotAdjacentCheck first route = true ↔
      finalNotAdjacentTo first route := by
  induction route with
  | nil => simp [finalNotAdjacentCheck, finalNotAdjacentTo]
  | cons later rest ih =>
      simp [finalNotAdjacentCheck, finalNotAdjacentTo, ih,
        finalAdjacentCheck_eq_false_iff]

/-- Boolean certificate for the absence of nonconsecutive contacts. -/
def finalRouteChordFreeCheck : List (Tile.Geometry.Position 3) → Bool
  | [] => true
  | [_] => true
  | first :: second :: rest =>
      finalNotAdjacentCheck first rest &&
        finalRouteChordFreeCheck (second :: rest)

/-- The route chord certificate is exact. -/
theorem finalRouteChordFreeCheck_eq_true_iff
    (route : List (Tile.Geometry.Position 3)) :
    finalRouteChordFreeCheck route = true ↔ finalRouteChordFree route := by
  induction route with
  | nil => simp [finalRouteChordFreeCheck, finalRouteChordFree]
  | cons first tail ih =>
      cases tail with
      | nil => simp [finalRouteChordFreeCheck, finalRouteChordFree]
      | cons second rest =>
          simp [finalRouteChordFreeCheck, finalRouteChordFree,
            finalNotAdjacentCheck_eq_true_iff, ih]

/-- Boolean certificate for a unique endpoint chord. -/
def finalRouteOnlyEndpointChordCheck
    (route : List (Tile.Geometry.Position 3)) : Bool :=
  finalRouteChordFreeCheck route.dropLast &&
    finalRouteChordFreeCheck route.tail &&
    match route.head?, route.getLast? with
    | some first, some last => finalAdjacentCheck first last
    | _, _ => false

/-- The endpoint-chord certificate is exact. -/
theorem finalRouteOnlyEndpointChordCheck_eq_true_iff
    (route : List (Tile.Geometry.Position 3)) :
    finalRouteOnlyEndpointChordCheck route = true ↔
      finalRouteOnlyEndpointChord route := by
  unfold finalRouteOnlyEndpointChordCheck finalRouteOnlyEndpointChord
  rw [Bool.and_eq_true, Bool.and_eq_true,
    finalRouteChordFreeCheck_eq_true_iff,
    finalRouteChordFreeCheck_eq_true_iff]
  cases route.head? <;> cases route.getLast? <;>
    simp [finalAdjacentCheck_eq_true_iff, and_assoc]

/-- Translation preserves an endpoint chord and introduces no other chord. -/
theorem finalRouteOnlyEndpointChord_map_translate
    (shift : Tile.Geometry.Position 3)
    {route : List (Tile.Geometry.Position 3)}
    (h : finalRouteOnlyEndpointChord route) :
    finalRouteOnlyEndpointChord
      (route.map (Tile.Geometry.Position.translate shift)) := by
  unfold finalRouteOnlyEndpointChord at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.map_dropLast]
    exact finalRouteChordFree_map_translate _ h.1
  · cases route with
    | nil => trivial
    | cons first rest =>
        exact finalRouteChordFree_map_translate _ h.2.1
  · rw [List.head?_map, List.getLast?_map]
    cases hfirst : route.head? with
    | none => simp [hfirst] at h
    | some first =>
        cases hlast : route.getLast? with
        | none => simp [hfirst, hlast] at h
        | some last =>
            have adjacent : Tile.Geometry.Adjacent first last := by
              simpa [hfirst, hlast] using h.2.2
            simpa [hfirst, hlast] using
              Tile.Geometry.Adjacent.translate shift adjacent

/-! ## 2. Receipt-turn selector detour -/

/-- Height of the reader band from which a final writer enters its private
column route.  Zero and one use opposite height-two bands. -/
def finalWriterInputHeight : Bool → ℤ
  | false => 2
  | true => -2

/-- Height of the writer band reached after the receipt-selector detour. -/
def finalWriterOutputHeight : Bool → ℤ
  | false => -3
  | true => 3

/-- The four finite detours that replace the direct input-to-output height
switch.  Every case enters the receipt selector `(3,6,-1)` from the east and
leaves it downward, so the selector's upward face remains blank toward the
future receipt.  Their cells avoid the fixed post-detour writer continuation;
cross-family face contacts are deliberately left to the inventory ledger. -/
def finalReceiptSelectorDetourDirections (input output : Bool) :
    List (Tile.Geometry.Direction 3) :=
  match input, output with
  | false, false =>
      [finalWest, finalWest, finalWest,
        finalDown, finalInward, finalDown, finalDown, finalOutward,
        finalWest, finalDown, finalDown,
        finalEast, finalEast, finalEast, finalEast, finalOutward]
  | false, true =>
      [finalWest, finalWest, finalWest,
        finalDown, finalInward, finalDown, finalDown, finalOutward,
        finalWest, finalDown, finalOutward, finalEast, finalDown,
        finalEast, finalEast, finalEast, finalEast,
        finalUp, finalUp, finalUp, finalUp, finalUp, finalUp, finalWest]
  | true, false =>
      [finalUp, finalWest, finalWest, finalWest, finalWest,
        finalDown, finalDown,
        finalEast, finalEast, finalEast, finalDown, finalEast,
        finalOutward, finalUp]
  | true, true =>
      [finalUp, finalOutward, finalWest, finalWest, finalInward,
        finalWest, finalWest, finalDown, finalInward,
        finalEast, finalEast, finalEast, finalUp, finalUp, finalEast,
        finalUp, finalOutward, finalOutward, finalUp, finalUp]

/-- Local cells of the complete input-to-output detour through the ordinary
receipt selector. -/
def finalReceiptSelectorDetourLocal (input output : Bool) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalPt 7 6 (finalWriterInputHeight input))
    (finalReceiptSelectorDetourDirections input output)

/-- Translation of the receipt-selector detour to writer column `column`. -/
def finalReceiptSelectorDetour (plane : ℤ) (column : ℕ)
    (input output : Bool) : List (Tile.Geometry.Position 3) :=
  finalPlaceSelectorRoute plane column
    (finalReceiptSelectorDetourLocal input output)

/-- The four local receipt-selector detours never revisit a cell. -/
theorem finalReceiptSelectorDetourLocal_nodup (input output : Bool) :
    (finalReceiptSelectorDetourLocal input output).Nodup := by
  cases input <;> cases output <;> decide

/-- Each local receipt-selector detour is an induced lattice path.  Contacts
with other writer segments are classified only after the full path is formed. -/
theorem finalReceiptSelectorDetourLocal_chordFree (input output : Bool) :
    finalRouteChordFree (finalReceiptSelectorDetourLocal input output) := by
  cases input <;> cases output <;> decide

/-- A placed receipt-selector detour never revisits a cell. -/
theorem finalReceiptSelectorDetour_nodup (plane : ℤ) (column : ℕ)
    (input output : Bool) :
    (finalReceiptSelectorDetour plane column input output).Nodup :=
  finalPlaceSelectorRoute_nodup
    (finalReceiptSelectorDetourLocal_nodup input output)

/-- Placement preserves the induced-path property of the detour. -/
theorem finalReceiptSelectorDetour_chordFree (plane : ℤ) (column : ℕ)
    (input output : Bool) :
    finalRouteChordFree
      (finalReceiptSelectorDetour plane column input output) :=
  finalPlaceSelectorRoute_chordFree
    (finalReceiptSelectorDetourLocal_chordFree input output)

/-- Consecutive receipt-selector detour cells are grid adjacent. -/
theorem finalReceiptSelectorDetour_isChain (plane : ℤ) (column : ℕ)
    (input output : Bool) :
    List.IsChain Tile.Geometry.Adjacent
      (finalReceiptSelectorDetour plane column input output) :=
  finalPlaceSelectorRoute_isChain
    (finalWalkCells_isChain _
      (finalReceiptSelectorDetourDirections input output))

/-- Every detour visits the future receipt-turn selector in its writer block. -/
theorem finalReceiptSelectorCell_mem_detour (plane : ℤ) (column : ℕ)
    (input output : Bool) :
    finalPt (20 * (column : ℤ) + 3) (plane + 6) (-1) ∈
      finalReceiptSelectorDetour plane column input output := by
  rw [finalReceiptSelectorDetour, finalPlaceSelectorRoute, List.mem_map]
  refine ⟨finalPt 3 6 (-1), ?_, by simp⟩
  cases input <;> cases output <;> decide

/-- The selector's east neighbour occurs immediately before it in every
detour, fixing the incoming selector face. -/
theorem finalReceiptSelectorEastNeighbor_mem_detour (plane : ℤ)
    (column : ℕ) (input output : Bool) :
    finalPt (20 * (column : ℤ) + 4) (plane + 6) (-1) ∈
      finalReceiptSelectorDetour plane column input output := by
  rw [finalReceiptSelectorDetour, finalPlaceSelectorRoute, List.mem_map]
  refine ⟨finalPt 4 6 (-1), ?_, by simp⟩
  cases input <;> cases output <;> decide

/-- The selector's lower neighbour occurs immediately after it in every
detour, fixing the outgoing selector face. -/
theorem finalReceiptSelectorLowerNeighbor_mem_detour (plane : ℤ)
    (column : ℕ) (input output : Bool) :
    finalPt (20 * (column : ℤ) + 3) (plane + 6) (-2) ∈
      finalReceiptSelectorDetour plane column input output := by
  rw [finalReceiptSelectorDetour, finalPlaceSelectorRoute, List.mem_map]
  refine ⟨finalPt 3 6 (-2), ?_, by simp⟩
  cases input <;> cases output <;> decide

/-- The detour preserves the old writer edge's input-dependent start and
output-dependent endpoint. -/
theorem finalReceiptSelectorDetourEnd (input output : Bool) :
    finalWalkEnd (finalPt 7 6 (finalWriterInputHeight input))
        (finalReceiptSelectorDetourDirections input output) =
      finalPt 7 7 (finalWriterOutputHeight output) := by
  cases input <;> cases output <;> decide

/-! ## 3. Phase-zero tail-turn selector mast -/

/-- Vertical distance from the mast's height-one entry to the mode-specific
selector height. -/
def finalTailSelectorMastDescent : FinalTailMode → ℕ
  | .scanCopy => 6
  | .decrement => 8

/-- The serial mast first moves to plane twelve, descends in lane 22, and
crosses the selector at plane thirteen.  It then moves one lane west, retreats
to plane eleven, rises to height two, and returns to the writer successor.
`targetMode` is the mode of the future tail whose selector is being installed,
not the mode of the writer currently executing. -/
def finalTailSelectorMastDirections (targetMode : FinalTailMode) :
    List (Tile.Geometry.Direction 3) :=
  List.replicate 4 finalOutward ++
  List.replicate (finalTailSelectorMastDescent targetMode) finalDown ++
  [finalOutward, finalWest] ++
  List.replicate 2 finalInward ++
  List.replicate (finalTailSelectorMastDescent targetMode + 1) finalUp ++
  List.replicate 3 finalInward ++
  [finalEast]

/-- Local cells of one corrected phase-zero selector mast. -/
def finalTailSelectorMastLocal (mode : FinalTailMode) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalPt 22 8 1) (finalTailSelectorMastDirections mode)

/-- The mast placed in ordinary writer column `column`. -/
def finalTailSelectorMast (mode : FinalTailMode) (plane : ℤ) (column : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalPlaceSelectorRoute plane column (finalTailSelectorMastLocal mode)

/-- The mast's finite local route is simple in both tail modes. -/
theorem finalTailSelectorMastLocal_nodup (mode : FinalTailMode) :
    (finalTailSelectorMastLocal mode).Nodup := by
  apply finalNodup_of_coordinate_check
  cases mode <;> rfl

/-- A placed tail-selector mast never revisits a cell. -/
theorem finalTailSelectorMast_nodup (mode : FinalTailMode) (plane : ℤ)
    (column : ℕ) :
    (finalTailSelectorMast mode plane column).Nodup :=
  finalPlaceSelectorRoute_nodup (finalTailSelectorMastLocal_nodup mode)

/-- Consecutive mast cells are grid adjacent. -/
theorem finalTailSelectorMast_isChain (mode : FinalTailMode) (plane : ℤ)
    (column : ℕ) :
    List.IsChain Tile.Geometry.Adjacent
      (finalTailSelectorMast mode plane column) :=
  finalPlaceSelectorRoute_isChain
    (finalWalkCells_isChain _ (finalTailSelectorMastDirections mode))

/-- The mast visits the sparse phase-zero selector deposited by this writer. -/
theorem finalSparseTailTurnSelectorCell_mem_mast (mode : FinalTailMode)
    (plane : ℤ) (column : ℕ) :
    finalSparseTailTurnSelectorCell mode (plane + 7) column ∈
      finalTailSelectorMast mode plane column := by
  rw [finalTailSelectorMast, finalPlaceSelectorRoute, List.mem_map]
  refine ⟨finalPt 22 13 (finalTailLowerHeight mode + 1), ?_, ?_⟩
  · cases mode <;> decide
  · rw [finalPlaceSelectorRouteCell_finalPt]
    apply finalPt_eq_iff.mpr
    simp
    omega

/-- Both mast modes reach the old writer successor above `C`.  Replacing the
direct `C`-to-successor edge by this route makes the selector deposit serial. -/
theorem finalTailSelectorMastEnd (mode : FinalTailMode) :
    finalWalkEnd (finalPt 22 8 1) (finalTailSelectorMastDirections mode) =
      finalPt 22 8 2 := by
  cases mode <;> decide

/-! ## 4. Lane-one forward-selector builder -/

/-- Descent from height zero to the mode-specific lower tail height. -/
def finalForwardSelectorBuilderDescent : FinalTailMode → ℕ
  | .scanCopy => 6
  | .decrement => 8

/-- Rise from the lower tail height to height minus one. -/
def finalForwardSelectorBuilderRise (mode : FinalTailMode) : ℕ :=
  finalForwardSelectorBuilderDescent mode - 1

/-- The corrected forward-selector builder starts at receipt cell `s4`,
travels outside the return's nonnegative lanes, deposits the lane-one blocker,
and rejoins receipt cell `s5` from below. -/
def finalForwardSelectorBuilderDirections (mode : FinalTailMode) :
    List (Tile.Geometry.Direction 3) :=
  List.replicate 2 finalWest ++
  List.replicate 6 finalOutward ++
  List.replicate (finalForwardSelectorBuilderDescent mode) finalDown ++
  List.replicate 2 finalEast ++
  List.replicate 7 finalInward ++
  List.replicate 3 finalWest ++
  List.replicate (finalForwardSelectorBuilderRise mode) finalUp ++
  List.replicate 3 finalEast ++
  [finalUp]

/-- Local cells of the lane-one forward-selector builder. -/
def finalForwardSelectorBuilderLocal (mode : FinalTailMode) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalPt 1 7 0) (finalForwardSelectorBuilderDirections mode)

/-- The forward-selector builder placed in pass `plane`. -/
def finalForwardSelectorBuilder (mode : FinalTailMode) (plane : ℤ) :
    List (Tile.Geometry.Position 3) :=
  finalPlaceSelectorRoute plane 0 (finalForwardSelectorBuilderLocal mode)

/-- The local forward-selector builder never revisits a cell. -/
theorem finalForwardSelectorBuilderLocal_nodup (mode : FinalTailMode) :
    (finalForwardSelectorBuilderLocal mode).Nodup := by
  apply finalNodup_of_coordinate_check
  cases mode <;> rfl

/-- Locally, the builder's only nonconsecutive contact is the intentional
contact between its receipt endpoints. -/
theorem finalForwardSelectorBuilderLocal_onlyEndpointChord
    (mode : FinalTailMode) :
    finalRouteOnlyEndpointChord (finalForwardSelectorBuilderLocal mode) := by
  apply (finalRouteOnlyEndpointChordCheck_eq_true_iff _).mp
  cases mode <;> rfl

/-- Placement preserves the builder's exact endpoint-chord ledger. -/
theorem finalForwardSelectorBuilder_onlyEndpointChord (mode : FinalTailMode)
    (plane : ℤ) :
    finalRouteOnlyEndpointChord (finalForwardSelectorBuilder mode plane) :=
  finalRouteOnlyEndpointChord_map_translate _
    (finalForwardSelectorBuilderLocal_onlyEndpointChord mode)

/-- A placed forward-selector builder never revisits a cell. -/
theorem finalForwardSelectorBuilder_nodup (mode : FinalTailMode) (plane : ℤ) :
    (finalForwardSelectorBuilder mode plane).Nodup :=
  finalPlaceSelectorRoute_nodup (finalForwardSelectorBuilderLocal_nodup mode)

/-- Consecutive forward-selector builder cells are grid adjacent. -/
theorem finalForwardSelectorBuilder_isChain (mode : FinalTailMode) (plane : ℤ) :
    List.IsChain Tile.Geometry.Adjacent
      (finalForwardSelectorBuilder mode plane) :=
  finalPlaceSelectorRoute_isChain
    (finalWalkCells_isChain _ (finalForwardSelectorBuilderDirections mode))

/-- The builder visits the lane-one selector required at the genuine tail
endpoint of the next pass. -/
theorem finalTailForwardSelectorCell_mem_builder (mode : FinalTailMode)
    (plane : ℤ) :
    finalTailForwardSelectorCell mode (plane + 7) ∈
      finalForwardSelectorBuilder mode plane := by
  rw [finalForwardSelectorBuilder, finalPlaceSelectorRoute, List.mem_map]
  refine ⟨finalPt 1 13 (finalTailLowerHeight mode), ?_, ?_⟩
  · cases mode <;> decide
  · rw [finalPlaceSelectorRouteCell_finalPt]
    apply finalPt_eq_iff.mpr
    simp
    omega

/-- Both builder modes rejoin receipt cell `s5` at local coordinate
`(1,6,0)`. -/
theorem finalForwardSelectorBuilderEnd (mode : FinalTailMode) :
    finalWalkEnd (finalPt 1 7 0)
        (finalForwardSelectorBuilderDirections mode) =
      finalPt 1 6 0 := by
  cases mode <;> decide

/-- The builder's start and end form the one intentional nonconsecutive
adjacency inherited from the adjacent receipt cells `s4` and `s5`. -/
theorem finalForwardSelectorBuilder_start_adjacent_end (mode : FinalTailMode) :
    Tile.Geometry.Adjacent (finalPt 1 7 0)
      (finalWalkEnd (finalPt 1 7 0)
        (finalForwardSelectorBuilderDirections mode)) := by
  rw [finalForwardSelectorBuilderEnd]
  exact ⟨finalInward, by simp⟩

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
