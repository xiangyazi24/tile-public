/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.StoreSpelling

@[expose] public section


/-!
# Fixed SELECT spelling grammar

The fourteen non-store heads and twenty store roles are the shared grammar
used by the namespace, store-class, and stronger written-bit arguments.
Only these fixed constructor alternatives are checked here. No generated
array census, ASCII validation of unknown payloads, or codebook certificate
is imported by this module.
-/

set_option autoImplicit false
namespace Tile.Construction.Select.StoreSpelling

/-- The 14 literal heads after `c43-r1-BF0` of the non-store side-`0` spellings. -/
def qHeads : List (List Char) :=
  [[':', 'e'], [':', 'g'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'b'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'c'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'd'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'e'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'l'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'n'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'o'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'q'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'r'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 's', 'a'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r'],
    [':', 'r']]

/-- `c43-r1-BF0`. -/
def bf0Chars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', '0']
/-- `:north[north17[base,store[`. -/
def storeChars : List Char :=
  [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
    '[', 'b', 'a', 's', 'e', ',',
    's', 't', 'o', 'r', 'e', '[']
/-- `c43-r1-BF0:north[north17[base,store[p,p:k{0},r,w,p:k{1},T]]]`. -/
def shapeChars (p0 r w tl : List Char) : List Char :=
  bf0Chars ++ (storeChars ++ (p0 ++ (',' :: (p0 ++ (':' :: 'k' :: '{' :: '0' :: '}' :: ',' ::
    (r ++ (',' :: (w ++ (',' :: (p0 ++ (':' :: 'k' :: '{' :: '1' :: '}' :: ',' ::
    (tl ++ [']', ']', ']']))))))))))))

/-- A store shape: class code, parity letter `p`, read field `r`, write field `w`, tail `T`. -/
abbrev Shape := Nat × List Char × List Char × List Char × List Char

/-- The 20 store-shaped templates (even: 8, odd: 12). -/
def storeShapes : Bool → List Shape
  | false =>
    [(112, ['e'], ['0'], ['0'], ['s', 'a', '-', 's', 'b']),
      (123, ['e'], ['0'], ['0'], ['s', 'b', '-', 's', 'c']),
      (184, ['e'], ['0'], ['1'], ['s', 'a', '-', 's', 'b']),
      (185, ['e'], ['0'], ['1'], ['s', 'b', '-', 's', 'c']),
      (235, ['e'], ['1'], ['0'], ['s', 'a', '-', 's', 'b']),
      (236, ['e'], ['1'], ['0'], ['s', 'b', '-', 's', 'c']),
      (286, ['e'], ['1'], ['1'], ['s', 'a', '-', 's', 'b']),
      (287, ['e'], ['1'], ['1'], ['s', 'b', '-', 's', 'c'])]
  | true =>
    [(7, ['o'], ['0'], ['0'], ['s', 'b', '-', 's', 'c']),
      (116, ['o'], ['0'], ['0'], ['s', 'a', '-', 's', 'a', '2']),
      (127, ['o'], ['0'], ['0'], ['s', 'a', '-', 's', 'b']),
      (138, ['o'], ['0'], ['1'], ['s', 'b', '-', 's', 'c']),
      (194, ['o'], ['0'], ['1'], ['s', 'a', '-', 's', 'a', '2']),
      (195, ['o'], ['0'], ['1'], ['s', 'a', '-', 's', 'b']),
      (196, ['o'], ['1'], ['0'], ['s', 'b', '-', 's', 'c']),
      (251, ['o'], ['1'], ['0'], ['s', 'a', '-', 's', 'a', '2']),
      (252, ['o'], ['1'], ['0'], ['s', 'a', '-', 's', 'b']),
      (253, ['o'], ['1'], ['1'], ['s', 'b', '-', 's', 'c']),
      (308, ['o'], ['1'], ['1'], ['s', 'a', '-', 's', 'a', '2']),
      (309, ['o'], ['1'], ['1'], ['s', 'a', '-', 's', 'b'])]

/-- The heads carry no `{`, `B` or `F` byte. -/
theorem qHeads_noByte : ∀ qc ∈ qHeads, NoByte 123 (String.ofList qc) ∧
    NoByte 66 (String.ofList qc) ∧ NoByte 70 (String.ofList qc) := by
  decide +kernel

/-- Each head is prefix-incomparable with `:north[north17[base,store[`. -/
theorem qHeads_sep : ∀ qc ∈ qHeads, ¬ qc <+: storeChars ∧ ¬ storeChars <+: qc := by
  decide +kernel

/-- The variable fields of a store shape carry no `{`, `B`, `F` byte, and the first three
no comma. -/
theorem storeShapes_fields (odd : Bool) : ∀ sh ∈ storeShapes odd,
    (NoByte 123 (String.ofList sh.2.1) ∧ NoByte 66 (String.ofList sh.2.1) ∧
      NoByte 70 (String.ofList sh.2.1) ∧ ',' ∉ sh.2.1) ∧
    (NoByte 123 (String.ofList sh.2.2.1) ∧ NoByte 66 (String.ofList sh.2.2.1) ∧
      NoByte 70 (String.ofList sh.2.2.1) ∧ ',' ∉ sh.2.2.1) ∧
    (NoByte 123 (String.ofList sh.2.2.2.1) ∧ NoByte 66 (String.ofList sh.2.2.2.1) ∧
      NoByte 70 (String.ofList sh.2.2.2.1) ∧ ',' ∉ sh.2.2.2.1) ∧
    (NoByte 123 (String.ofList sh.2.2.2.2) ∧ NoByte 66 (String.ofList sh.2.2.2.2) ∧
      NoByte 70 (String.ofList sh.2.2.2.2)) := by
  cases odd <;> decide +kernel

/-! ## Route-private heads and prefix extraction (shared by the odd-spell and gate-kind consumers) -/

/-- `c43-r1-FUP0`. -/
def fupChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '0']
/-- `c43-r1-n`. -/
def lftChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'n']

/-- A string whose character list has `pre` as a prefix begins with `pre`. -/
theorem prefix_of_isPrefixOf {s : String} {cs pre : List Char} (ht : s.toList = cs)
    (h : pre.isPrefixOf cs = true) : ∃ R, s = String.ofList pre ++ R := by
  obtain ⟨R, hR⟩ := List.isPrefixOf_iff_prefix.mp h
  refine ⟨String.ofList R, ?_⟩
  apply String.toList_injective
  rw [ht, ← hR]
  simp [String.toList_append]

/-- `f n x₀ && f (n+1) x₁ && …`. -/
def allIdx {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | n, x :: xs => f n x && allIdx f (n + 1) xs

/-- Reading one entry out of a passed `allIdx` check. -/
theorem allIdx_get {α : Type} (f : Nat → α → Bool) :
    ∀ (n : Nat) (l : List α) (i : Nat) (x : α), allIdx f n l = true → l[i]? = some x →
      f (n + i) x = true
  | _, [], _, _, _, h => by simp at h
  | n, y :: ys, 0, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simpa using hl.1
  | n, y :: ys, i + 1, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      have := allIdx_get f (n + 1) ys i x hl.2 (by simpa using h)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

end Tile.Construction.Select.StoreSpelling
