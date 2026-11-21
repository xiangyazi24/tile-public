/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Decoder
public import Tile.Construction.Select.OddSpell
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# Actual odd elbow downward faces: old source or first store role

The first import is the checkpoint-13 draft, reported green by CHECK-21.
No build, stock evaluation or new finite validator was run for this revision.
The store-prefix proof reuses descriptor_store_text, whose existing source
proof performs finite StoreRole constructor checks, and shape_split.

The source-specific proof inspects eight nonmatching windows and the first
matching triple of each of the four shapes on each side. The remaining
shape suffix is universally quantified in the structural proof. Four
point lookups use the actual balanced descriptor tree, not its list/array
materialization or a catalogue traversal.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowSemantic

open Tile.ATAM Tile.Construction.Select.Select
open Tile.Checker.CBPDescriptor
open Tile.Construction.Select.Decoder

/-- SA-to-SA2 is a semantic role determined by both source bits. -/
def firstStoreRole : Bool → Bool → StoreRole true
  | false, false => .o_r0_w0_sa_sa2
  | false, true => .o_r0_w1_sa_sa2
  | true, false => .o_r1_w0_sa_sa2
  | true, true => .o_r1_w1_sa_sa2

/-- The read-one source has the same eight-window boundary, although its
choice slot occurs earlier. Read-zero reuses the existing source theorem. -/
theorem odd_source_skips_first_store (d : Fin 4) (b bp : Bool) :
    SkipsStore 8 ((Tile.Construction.Family.Select.oddData d).slots b bp) := by
  cases b
  · exact odd_source_skips_commit_prefix d bp
  · fin_cases d <;> cases bp <;> repeat' apply SkipsStore.step
    all_goals first | rfl | exact SkipsStore.zero _

/-- Actual source slots 8, 9 and 10 form the first store triple. Only
those constructors and their prefix are projected; the tail stays opaque. -/
theorem odd_first_store_source (d : Fin 4) (b bp : Bool) :
    ∃ a b' c : Slot, ∃ rest : List Slot,
      ((Tile.Construction.Family.Select.oddData d).slots b bp).drop 8 = a :: b' :: c :: rest ∧
      Tile.Construction.Passes.Cbp.Elbow.storeMatch a b' c = true ∧
      a.2.1.fxm = some ((firstStoreRole b bp).classIndex, [Sel.s, Sel.t]) := by
  fin_cases d <;> cases b <;> cases bp
  all_goals exact ⟨_, _, _, _, rfl, rfl, rfl⟩

end Tile.Construction.Select.OddElbowSemantic
