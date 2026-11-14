/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamilySelect
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated

@[expose] public section


/-!
# The odd SELECT commit cell after the elbow rewrite

`Data.elbow` replaces only the first store triple.  The source shapes have
eight slots before the read-zero commit cell, and none of those eight slots
starts a matching triple.  The commit cell starts the matching triple, so
its position and choice mode survive while its kind becomes `saKind`.

The proof follows the recursive source rewrite.  It neither searches a tile
stock nor introduces a table of decoded tiles.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.R5SelectStructuralDecoder

open Tile.ATAM Tile.Section4.Round3.PassDriverSelect

/-! A structural certificate for a prefix traversed by `elbowSlots`. -/

/-- The first `n` recursive calls skip their head because its three-slot
window does not match the store pattern.  The suffix is left unrestricted. -/
inductive SkipsStore : Nat → List Slot → Prop
  | zero (slots : List Slot) : SkipsStore 0 slots
  | step (a b c : Slot) (rest : List Slot) (n : Nat)
      (noMatch : CBPElbow.storeMatch a b c = false)
      (tail : SkipsStore n (b :: c :: rest)) :
      SkipsStore (n + 1) (a :: b :: c :: rest)

/-- Skipping a nonmatching prefix commutes with dropping that prefix.
This is an induction on the recursive elbow rewrite, independent of any
particular SELECT family or list length. -/
theorem elbowSlots_drop_of_skips {n : Nat} {slots : List Slot}
    (h : SkipsStore n slots) :
    (CBPElbow.elbowSlots slots).drop n =
      CBPElbow.elbowSlots (slots.drop n) := by
  induction h with
  | zero slots => rfl
  | step a b c rest n noMatch tail ih =>
      rw [CBPElbow.elbowSlots, noMatch]
      simpa only [Bool.false_eq_true, if_false, List.drop_succ_cons] using ih

/-- The first eight source slots of every odd read-zero SELECT shape are
before the store triple.  Only the four source constructors and two written
bits are exposed; the remaining route is never scanned. -/
theorem odd_source_skips_commit_prefix (d : Fin 4) (bp : Bool) :
    SkipsStore 8 ((FamilySelect.oddData d).slots false bp) := by
  fin_cases d <;> cases bp <;> repeat' apply SkipsStore.step
  all_goals first | rfl | exact SkipsStore.zero _

/-- After the eight unchanged source slots, the head is the commit cell at
`(0,-1,0)`, with the store bond moved by `saKind` and choice mode retained. -/
theorem odd_elbow_commit_head (d : Fin 4) (bp : Bool) :
    (((FamilySelect.oddData d).elbow.slots false bp).drop 8).head? =
      some (pos 0 (-1) 0,
        CBPElbow.saKind ((FamilySelect.oddData d).choiceKind false bp),
        Mode.choice) := by
  change ((CBPElbow.elbowSlots
    ((FamilySelect.oddData d).slots false bp)).drop 8).head? = _
  rw [elbowSlots_drop_of_skips (odd_source_skips_commit_prefix d bp)]
  fin_cases d <;> cases bp <;> rfl

/-- The actual odd elbow shape has the transformed choice slot at index 8.
This identifies both the original source coordinate and the full slot value. -/
theorem odd_elbow_commit_getElem? (d : Fin 4) (bp : Bool) :
    ((FamilySelect.oddData d).elbow.slots false bp)[8]? =
      some (pos 0 (-1) 0,
        CBPElbow.saKind ((FamilySelect.oddData d).choiceKind false bp),
        Mode.choice) := by
  simpa only [List.head?_drop] using odd_elbow_commit_head d bp

/-- The transformed choice slot belongs to the source elbow shape, without
stock lookup, well-formedness assumptions, or a carried decoder premise. -/
theorem odd_elbow_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0,
      CBPElbow.saKind ((FamilySelect.oddData d).choiceKind false bp),
      Mode.choice) : Slot) ∈
        (FamilySelect.oddData d).elbow.slots false bp := by
  exact List.mem_of_mem_drop
    (List.mem_of_mem_head? (odd_elbow_commit_head d bp))

end Tile.Section4.U4.R5SelectStructuralDecoder

#print axioms Tile.Section4.U4.R5SelectStructuralDecoder.odd_elbow_commit_getElem?
#print axioms Tile.Section4.U4.R5SelectStructuralDecoder.odd_elbow_commit_mem
