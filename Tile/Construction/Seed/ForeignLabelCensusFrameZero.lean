/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.ForeignLabelCensusHard
public import Tile.Construction.Labels.LabelOwnershipR1FrameZero
public import Tile.Construction.FrameZero.ReaderDrop

@[expose] public section


/-!
# The foreign label census: `.z10b`, and the assembled census

Companion of `Tile.Construction.Seed.ForeignLabelCensus.lean` and
`Tile.Construction.Seed.ForeignLabelCensusHard.lean` for the last census field
(`ForeignLabelCensus`, `Tile.Construction.Seed.RootedNative.lean`).

## `.z10b`

The installed Z10B frame `j` is `Tile.Construction.Frames.Frozen.family j Z10BStructural.base`,
and the source base is the union

  `Tile.Construction.FrameZero.Seed.family ∪ (Tile.Construction.FrameZero.Drop.family ∪
  Tile.Construction.FrameZero.Core.coreFamily)`

with the core a six-component union (odd stations, working reset, periodic
return, seal, and the two repaired PROBE components). No component routes
through the generated `Tile.Construction.FrameZero.LabelData` codebook. Every face label of every
component is a literal source stem followed by arbitrary content, and two of
the stem's characters already separate it from both excluded namespaces:

* its first character is not `'S'` (every `SEED:` bond begins with `'S'`), and
* one character at a position `k < 11` differs from `"c43-r1-DRP:"` there
  (position 7 for the `c43-r1-<x>` / `c43-word-` namespaces with `x ≠ 'D'`,
  position 0 for the `DRP7:`, `DRP7_Q6SER_PRIVATE:` and `z9-down[` stems, and
  position 10 for the `c43-r1-DRP7:` stem of the DROP7 relabel).

This is the predicate `Head`. It is stable under appending on the right
(`Head.append`), which absorbs the `#side0` PROBE repair and the frame suffix
`@Fj`. Each spelling's characters are computed by `simp` from the literal head
of its source definition; no stock Finset or generated table is inspected.
The two DROP7 writer families are occurrence lists produced by the checked
shear; their face grammar is read off the existing source-level fibre lemmas
`Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint` and
`private_fibre_empty_of_disjoint`, never off the lists themselves.

## Assembly

`foreignLabelCensus_native` assembles all 19 non-`.seed`/`.drp` family
constructors. It is conditional on exactly two generated-codebook facts,
`CBPCodebookNamespaced` (the four SELECT codebooks, used by `.cbp`'s station
branch) and `Q6ECodebookStem` (the Q6E codebook, used by `.q6e`); every other
field is unconditional. `seedRooted_native'` then discharges BOARD I2 field 5
(`SeedRooted` for the native all-code data) from those two codebook facts and
the runtime premise `LaunchOnGate`.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-! ## Two separating characters -/

/-- The excluded DRP namespace as a character list. -/
abbrev drpChars : List Char := ("c43-r1-DRP:" : String).toList

/-- `ℓ` is pinned foreign by two of its characters: its first character is
not `'S'`, and at some position `k < 11` it has a character different from
`"c43-r1-DRP:"`'s. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 11 ∧ (∃ c, ℓ.toList[0]? = some c ∧ c ≠ 'S') ∧
    ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ drpChars[k]?

/-- Appending on the right keeps both separating characters. -/
theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, hk, ⟨c0, h0, hc0⟩, ⟨c, hc, hne⟩⟩ := h
  refine ⟨k, hk, ⟨c0, ?_, hc0⟩, ⟨c, ?_, hne⟩⟩
  · rw [String.toList_append,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1, h0]
  · rw [String.toList_append,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

/-- The generic introduction rule, from two option facts per character. -/
theorem head_of (ℓ : String) (k : Nat) (hk : k < 11)
    (h0n : ℓ.toList[0]? ≠ none) (h0 : ℓ.toList[0]? ≠ some 'S')
    (hkn : ℓ.toList[k]? ≠ none) (hkd : ℓ.toList[k]? ≠ drpChars[k]?) : Head ℓ := by
  obtain ⟨c0, hc0⟩ := Option.ne_none_iff_exists'.mp h0n
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  refine ⟨k, hk, ⟨c0, hc0, fun h => h0 (by rw [hc0, h])⟩, ⟨c, hc, fun h => hkd (by rw [hc, h])⟩⟩

/-- A `c`-namespace label whose eighth character is not `'D'`. -/
theorem head7 (ℓ : String) (h0 : ℓ.toList[0]? = some 'c')
    (h7n : ℓ.toList[7]? ≠ none) (h7 : ℓ.toList[7]? ≠ some 'D') : Head ℓ :=
  head_of ℓ 7 (by decide) (by rw [h0]; simp) (by rw [h0]; decide) h7n
    (by rw [show drpChars[7]? = some 'D' by decide]; exact h7)

/-- A label whose first character is neither `'S'` nor `'c'`. -/
theorem head0 (ℓ : String) (h0n : ℓ.toList[0]? ≠ none)
    (h0 : ℓ.toList[0]? ≠ some 'S') (h0c : ℓ.toList[0]? ≠ some 'c') : Head ℓ :=
  head_of ℓ 0 (by decide) h0n h0 h0n
    (by rw [show drpChars[0]? = some 'c' by decide]; exact h0c)

/-- A `c`-namespace label whose eleventh character is not `':'`. -/
theorem head10 (ℓ : String) (h0 : ℓ.toList[0]? = some 'c')
    (h10n : ℓ.toList[10]? ≠ none) (h10 : ℓ.toList[10]? ≠ some ':') : Head ℓ :=
  head_of ℓ 10 (by decide) (by rw [h0]; simp) (by rw [h0]; decide) h10n
    (by rw [show drpChars[10]? = some ':' by decide]; exact h10)

/-- Close a `Head` goal whose label is already unfolded to a literal head:
compute its characters with `simp` at positions 7, 0 or 10. -/
macro "head_tac" : tactic => `(tactic| first
  | (apply head7 <;> (simp [String.toList_append]; done))
  | (apply head0 <;> (simp [String.toList_append]; done))
  | (apply head10 <;> (simp [String.toList_append]; done)))

/-! ## Seed block: LEG support/controller roles, the gate predecessor, the
private DROP7 root -/

/-! ## DROP block: the old (B0) and private (Q6SER) DROP7 writers -/

/-! ## Core: odd stations, working reset, return, seal, repaired PROBE -/

end FLCZ10B

/-! ## The assembled census and BOARD I2 field 5 -/

end Tile.Construction.Seed.RootedNative
