/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Paper.SelectionAutomaton

@[expose] public section


/-!
# The Figure-13 encoding of a whole target tile set, and the output layer's read

Meunier et al., §4.2.1 (paper p. 27) prints the *entire* target tile set as one
string by the algorithm of Figure 13: for each tile index `i` in the
enumeration `t₀, …, t_{|T|-1}` it prints `i` in binary and then, for each of the
four compass sides `N, E, S, W`, the marked list of every tile index, the mark
being `n`/`y`/`f` exactly as `Tile.Section4.Paper.SideEncoder` prints it.
§4.2.5 (paper p. 31) then says what the output layer does with that listing:

> the bits of `t` pass through the encoding of `T`; matching bits are marked;
> the uniquely matching tile type number is identified; subsequent rows select
> the encoding of the appropriate side.

This module is the pure-data half of that: no assembly, no producibility, no
geometry beyond the four faces of a planar cell.

## What is modelled, and what is deliberately not

* `Side4` and `Side4.dir` fix the compass convention.  Axis `1` is the
  north/south axis and axis `0` the east/west axis, so
  `N ↦ ⟨1, positive⟩`, `E ↦ ⟨0, positive⟩`, `S ↦ ⟨1, negative⟩`,
  `W ↦ ⟨0, negative⟩`.  This is the same convention as
  `Tile.Section4.Encoding.BindingMatrix.DirectionSlot.direction`, and `Side4.opp`
  is the involution with `dir (opp s) = (dir s).opposite`.
* `TileRecord` and `encT` are the Figure-13 listing itself, as *data*: one
  record per tile type, carrying its index and its four marked side strings.
  Two things in Figure 13 are dropped on purpose because they are layout rather
  than content: the literal separators `B`, `D`, `F` and the `N`/`E`/`S`/`W`
  side markers (the record is a function on `Side4` instead), and the binary
  numerals (an index is a real `Fin code.tiles.length`; laying its bits out
  as tiles is the gadget layer's business).
* `bitsOf` and `matchRun` are the identification step, and there the bits *are*
  the point: an index is compared against a record's index one bit at a time by
  a left fold carrying a single "equal so far" bit, which is what a row of
  read-write gadgets can actually compute.  The width `idWidth` is
  `Nat.size |T|`, the least `w` with `|T| ≤ 2 ^ w`; the paper's extra padding
  digit is layout.
* `readOff` reads a *printed side string* back as a set of target tiles, by the
  same `n`-filtering rule as `SideEncoder.listOf`, and
  `extracted_side_is_binding` is the statement H3 consumes: what the output
  layer copies out of the identified record for side `s` names exactly the
  binding set of that tile across `dir s`.

Everything is generic in `code` and `hcode`; `tiles_nodup` is not used.
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Paper
namespace TileSetEncoder

open ATAM Geometry Simulation SideEncoder

/-! ## 1. The four sides Figure 13 prints -/

/-- The four compass sides printed, in Figure 13's order, for one tile type. -/
inductive Side4
  | N
  | E
  | S
  | W
  deriving DecidableEq, Repr

namespace Side4

/-- The planar face named by a compass side.  Axis `1` is north/south, axis `0`
is east/west; the positive sign points north and east. -/
def dir : Side4 → Direction 2
  | N => ⟨1, .positive⟩
  | E => ⟨0, .positive⟩
  | S => ⟨1, .negative⟩
  | W => ⟨0, .negative⟩

/-- The opposite compass side. -/
def opp : Side4 → Side4
  | N => S
  | E => W
  | S => N
  | W => E

@[simp]
theorem opp_opp (s : Side4) : s.opp.opp = s := by
  cases s <;> rfl

/-- `opp` is the compass reading of `Direction.opposite`. -/
@[simp]
theorem dir_opp (s : Side4) : s.opp.dir = s.dir.opposite := by
  cases s <;> rfl

/-- Distinct compass sides name distinct faces. -/
theorem dir_injective : Function.Injective dir := by
  intro a b h
  cases a <;> cases b <;> revert h <;> decide

end Side4

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-! ## 2. One record of the listing -/

/-- The Figure-13 string of one compass side of one target tile. -/
def sideString4 (t' : TargetTile code) (s : Side4) :
    List (Mark × Fin code.tiles.length) :=
  SideEncoder.sideString code hcode t' s.dir

/-- One entry of the Figure-13 listing: a tile type's number together with the
four marked side strings printed after it. -/
structure TileRecord (code : CanonicalTargetCode 2) where
  /-- The tile type's position in the enumeration `t₀, …, t_{|T|-1}`. -/
  id : Fin code.tiles.length
  /-- The Figure-13 marked list printed for each compass side. -/
  sides : Side4 → List (Mark × Fin code.tiles.length)

/-- The record Figure 13 prints for the tile type at index `j`. -/
def record (j : Fin code.tiles.length) : TileRecord code where
  id := j
  sides s := sideString4 code hcode (tileAt code j) s

/-- **The Figure-13 listing of the whole target tile set**, in enumeration
order. -/
def encT : List (TileRecord code) :=
  List.ofFn (record code hcode)

/-- The listing has one record per target tile type. -/
theorem encT_length : (encT code hcode).length = code.tiles.length := by
  simp [encT]

/-- The `j`-th record of the listing is the record of index `j`. -/
theorem encT_getElem (j : Fin code.tiles.length) :
    (encT code hcode)[(j : ℕ)]'(by rw [encT_length]; exact j.isLt)
      = record code hcode j := by
  simp [encT]

/-- Every record of the listing is the record of its own index. -/
theorem mem_encT_iff (r : TileRecord code) :
    r ∈ encT code hcode ↔ ∃ j, record code hcode j = r := by
  simp [encT, List.mem_ofFn]

/-! ## 3. Extraction: the side string the output layer copies -/

/-- The side string the output layer reads out of the listing for tile index
`j` and compass side `s`. -/
def sideOf (j : Fin code.tiles.length) (s : Side4) :
    List (Mark × Fin code.tiles.length) :=
  ((encT code hcode)[(j : ℕ)]'(by rw [encT_length]; exact j.isLt)).sides s

/-- The record's identifying number is the index it was printed for. -/
theorem record_id (j : Fin code.tiles.length) : (record code hcode j).id = j :=
  rfl

/-- The record's side field is the `SideEncoder` string of that side. -/
theorem record_sides (j : Fin code.tiles.length) (s : Side4) :
    (record code hcode j).sides s
      = SideEncoder.sideString code hcode (tileAt code j) s.dir :=
  rfl

/-- **Extraction is the encoder.**  What the output layer pulls out of the
listing for `(j, s)` is exactly the Figure-13 string of side `dir s` of the
`j`-th target tile. -/
theorem sideOf_eq_sideString (j : Fin code.tiles.length) (s : Side4) :
    sideOf code hcode j s
      = SideEncoder.sideString code hcode (tileAt code j) s.dir := by
  rw [sideOf, encT_getElem, record_sides]

/-- The extracted side string lists every tile type exactly once. -/
theorem sideOf_length (j : Fin code.tiles.length) (s : Side4) :
    (sideOf code hcode j s).length = code.tiles.length := by
  rw [sideOf_eq_sideString, sideString_length]

/-! ## 4. Reading a copied side string back as a set of target tiles -/

/-- The target tiles named by a printed side string: every entry whose mark is
not `n`, decoded at its index.  This is `SideEncoder.listOf`'s rule, but applied
to an arbitrary copied list rather than to the string of a fixed anchor. -/
def readOff (l : List (Mark × Fin code.tiles.length)) : Finset (TargetTile code) :=
  (l.filterMap fun p => if p.1 = Mark.n then none else some (tileAt code p.2)).toFinset

/-- On the encoder's own output, `readOff` is `SideEncoder.listOf`. -/
theorem readOff_sideString (t' : TargetTile code) (e : Direction 2) :
    readOff code (SideEncoder.sideString code hcode t' e) = listOf code hcode t' e :=
  rfl

/-- **The listing is correct side by side.**  Reading back the side string the
output layer copies for `(j, s)` recovers exactly the binding set of the `j`-th
target tile across `dir s`. -/
theorem listOf_sideOf (j : Fin code.tiles.length) (s : Side4) :
    readOff code (sideOf code hcode j s)
      = bindingSet code hcode (tileAt code j) s.dir := by
  rw [sideOf_eq_sideString, readOff_sideString, listOf_eq_bindingSet]

/-! ## 5. Identification: matching the selected number against the listing -/

/-- The number of bits used to write a tile type's number: the least `w` with
`|T| ≤ 2 ^ w`. -/
def idWidth : ℕ := Nat.size code.tiles.length

/-- The bits of a tile type's number, least significant first. -/
def bitsOf (j : Fin code.tiles.length) : Fin (idWidth code) → Bool :=
  fun i => (j : ℕ).testBit (i : ℕ)

/-- Every tile type number fits in `idWidth` bits. -/
theorem lt_two_pow_idWidth (j : Fin code.tiles.length) :
    (j : ℕ) < 2 ^ idWidth code :=
  lt_trans j.isLt (Nat.lt_size_self code.tiles.length)

/-- The printed bits determine the tile type number. -/
theorem bitsOf_injective : Function.Injective (bitsOf code) := by
  intro j k h
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < idWidth code
  · exact congrFun h ⟨i, hi⟩
  · have hle : idWidth code ≤ i := not_lt.mp hi
    have hpow : (2 : ℕ) ^ idWidth code ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by norm_num) hle
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_two_pow_idWidth code j) hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_two_pow_idWidth code k) hpow)]

/-- The identification row's one-bit state machine: fold left across the width,
carrying a single "equal so far" bit that is cleared at the first mismatch. -/
def matchRun (target bits : Fin (idWidth code) → Bool) : Bool :=
  (List.ofFn fun i => target i == bits i).foldl (fun acc b => acc && b) true

private theorem foldl_and (b : Bool) (l : List Bool) :
    l.foldl (fun acc x => acc && x) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

/-- The "equal so far" bit survives the whole fold exactly when every bit
matched. -/
theorem matchRun_eq_true_iff (target bits : Fin (idWidth code) → Bool) :
    matchRun code target bits = true ↔ ∀ i, target i = bits i := by
  rw [matchRun, foldl_and]
  simp

/-- **The match is exact.**  Running the selected number's bits against a
record's number succeeds precisely on that record. -/
theorem matchRun_iff (j k : Fin code.tiles.length) :
    matchRun code (bitsOf code j) (bitsOf code k) = true ↔ j = k := by
  rw [matchRun_eq_true_iff]
  constructor
  · intro h
    exact bitsOf_injective code (funext h)
  · rintro rfl
    intro _
    rfl

theorem matchRun_self (j : Fin code.tiles.length) :
    matchRun code (bitsOf code j) (bitsOf code j) = true :=
  (matchRun_iff code j j).mpr rfl

/-- **The uniquely matching tile type number is identified.**  Passing the bits
of the selected number `j` through the whole Figure-13 listing marks exactly one
record, the one printed for `j`. -/
theorem identify_unique (j : Fin code.tiles.length) :
    ∃! k : Fin code.tiles.length,
      matchRun code (bitsOf code j) (bitsOf code (record code hcode k).id) = true := by
  refine ⟨j, ?_, ?_⟩
  · change matchRun code (bitsOf code j) (bitsOf code (record code hcode j).id) = true
    rw [record_id]
    exact matchRun_self code j
  · intro k hk
    rw [record_id] at hk
    exact ((matchRun_iff code j k).mp hk).symm

/-! ## 6. The statement H3 consumes -/

/-- **End to end.**  For the selected tile number `j` and compass side `s`, the
list the output layer copies out of the Figure-13 listing names exactly the
target tiles that bind to the `j`-th tile across `dir s`. -/
theorem extracted_side_is_binding (j : Fin code.tiles.length) (s : Side4)
    (t : TargetTile code) :
    t ∈ readOff code (sideOf code hcode j s) ↔
      t ∈ bindingSet code hcode (tileAt code j) s.dir := by
  rw [listOf_sideOf]

/-- The same, routed through the identification step: whichever record the bits
of `j` mark, the side it hands on is `j`'s binding set across that side. -/
theorem identified_side_is_binding (j k : Fin code.tiles.length) (s : Side4)
    (hk : matchRun code (bitsOf code j) (bitsOf code (record code hcode k).id) = true)
    (t : TargetTile code) :
    t ∈ readOff code ((record code hcode k).sides s) ↔
      t ∈ bindingSet code hcode (tileAt code j) s.dir := by
  rw [record_id] at hk
  obtain rfl := ((matchRun_iff code j k).mp hk).symm
  rw [record_sides, readOff_sideString, listOf_eq_bindingSet]

/-- The selection row and the output layer, joined: a completed tile-selection
row over the input side string `(t', e)` picks a genuine binder, and the side
the output layer then emits for it is that binder's own binding set. -/
theorem selected_output_side {t' : TargetTile code} {e : Direction 2}
    {acts : Fin code.tiles.length → SelectionAutomaton.Act}
    {j : Fin code.tiles.length}
    (h : SelectionAutomaton.run code hcode t' e SelectionAutomaton.SelState.unselected acts
      = some (SelectionAutomaton.SelState.selected j)) (s : Side4) :
    tileAt code j ∈ bindingSet code hcode t' e ∧
      ∀ t, t ∈ readOff code (sideOf code hcode j s) ↔
        t ∈ bindingSet code hcode (tileAt code j) s.dir :=
  ⟨SelectionAutomaton.complete_selects_binding_mem code hcode t' e h,
    extracted_side_is_binding code hcode j s⟩

#print axioms encT_length
#print axioms sideOf_eq_sideString
#print axioms listOf_sideOf
#print axioms matchRun_iff
#print axioms identify_unique
#print axioms extracted_side_is_binding
#print axioms identified_side_is_binding
#print axioms selected_output_side

end TileSetEncoder
end Paper
end Section4
end Tile
