/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectKeyedSep
public import Tile.Section4.U4.FamilySelect
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Data.List.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice

@[expose] public section


/-!
# SELECT labels shared between two sides are in the BF namespace

Behind `R5SelectConfine.Facts.crossSide` (field 8, `take_last`): a label carried both by a tile
of side `i` and (on the opposite face) by a tile of side `i' ≠ i` of the physical SELECT families
is no `BStem` (it is not separated from `c43-r1-BF`).

* `side_label`: every label of a side-`i` physical SELECT tile begins with `c43-r1-BF`, or is one
  of the four framed keyed `FUP`/`LFT` launches of side `i` (`launchSet i`). Station tiles: their
  stock labels spell as `c43-r1-BF<i>…` (`stock_digitBF`, `stock_digitBFP`); keyed tiles: one
  `decide +kernel` pass per side over every parity, key and port on UTF-8 bytes (`keyedBFCheck`).
* `launchSet_not_bf`, `launchSet_disjoint`: the launch labels do not begin with `c43-r1-BF`, and
  two sides share none (side digit or frame suffix).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SelectStoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.PassDriverSelect
open FamilySelectKeyedRouteStructural (Key Port)

/-- `c43-r1-BF`. -/
def bfChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F']

/-- The framed keyed `FUP` and `LFT` launches of side `i`. -/
def launchSet (i : Fin 4) : List String :=
  [false, true].flatMap fun par => [Key.fup, Key.bterm].map fun key =>
    FrozenFrames.label (CBPElbow.cbpFrameIndex i)
      (FamilySelectKeyedRouteStructural.spell i par key .launch)

/-- Every keyed spelling of side `k` begins with `c43-r1-BF`, but the `FUP`/`LFT` launches. -/
def keyedBFCheck (k : Fin 4) : Bool :=
  [false, true].all fun parity => [Key.align, .pace, .fup, .bterm].all fun key =>
    allPorts.all fun p =>
      decide (p = .launch ∧ (key = .fup ∨ key = .bterm)) ||
      match Q6ECodebook.asciiDecode
          (FamilySelectKeyedRouteStructural.spell k parity key p).toByteArray.data.toList with
      | none => false
      | some cs => bfChars.isPrefixOf cs

theorem keyedBFCheck_0 : keyedBFCheck 0 = true := by decide +kernel
theorem keyedBFCheck_1 : keyedBFCheck 1 = true := by decide +kernel
theorem keyedBFCheck_2 : keyedBFCheck 2 = true := by decide +kernel
theorem keyedBFCheck_3 : keyedBFCheck 3 = true := by decide +kernel

theorem keyedBFCheck_all (k : Fin 4) : keyedBFCheck k = true :=
  match k with
  | 0 => keyedBFCheck_0
  | 1 => keyedBFCheck_1
  | 2 => keyedBFCheck_2
  | 3 => keyedBFCheck_3

theorem keyed_bf (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    (p = .launch ∧ (key = .fup ∨ key = .bterm)) ∨
      bfChars <+: (FamilySelectKeyedRouteStructural.spell k parity key p).toList := by
  have h := keyedBFCheck_all k
  unfold keyedBFCheck at h
  simp only [List.all_eq_true] at h
  have h1 := h parity (by cases parity <;> simp) key (by cases key <;> simp) p (mem_allPorts p)
  rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
  · exact Or.inl (of_decide_eq_true h2)
  · right
    split at h2
    · cases h2
    · rename_i cs hcs
      rw [Q6ECodebook.asciiDecode_toList _ cs hcs]
      exact List.isPrefixOf_iff_prefix.mp h2

theorem launchSet_not_bf : ∀ i : Fin 4, ∀ ℓ ∈ launchSet i, ¬ bfChars <+: ℓ.toList := by
  decide +kernel

theorem launchSet_disjoint : ∀ i i' : Fin 4, i ≠ i' → ∀ ℓ ∈ launchSet i, ℓ ∉ launchSet i' := by
  decide +kernel

theorem evenData_stockCheckU (k : Fin 4) : stockCheck (FamilySelect.evenData k) = true :=
  match k with
  | 0 => stockCheck_BF
  | 1 => stockCheck_BF1e
  | 2 => stockCheck_BF2e
  | 3 => stockCheck_BF3e

theorem oddData_stockCheckU (k : Fin 4) :
    stockCheckP true (FamilySelect.oddData k).elbow = true :=
  match k with
  | 0 => stockCheckP_BF0o
  | 1 => stockCheckP_BF1o
  | 2 => stockCheckP_BF2o
  | 3 => stockCheckP_BF3o

theorem bf_label (j : Fin 4) (s : String) (h : bfChars <+: s.toList) :
    bfChars <+: (FrozenFrames.label j s).toList := by
  unfold FrozenFrames.label
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem bf_of_digit (i : Fin 4) (s rest : String) (h : s = "c43-r1-BF" ++ toString i.val ++ rest) :
    bfChars <+: s.toList := by
  rw [h, String.append_assoc, String.toList_append,
    show ("c43-r1-BF" : String).toList = bfChars by decide]
  exact List.prefix_append _ _

end Tile.Section4.U4.SelectStoreSpelling

#print axioms Tile.Section4.U4.SelectStoreSpelling.launchSet_disjoint
