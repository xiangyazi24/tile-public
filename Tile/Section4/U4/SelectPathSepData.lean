/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectGateKinds
public import Tile.Section4.U4.SelectKeyedSep
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Init.Data.Repr

@[expose] public section


/-!
# Internal even path labels are spelled by no odd tile and no keyed port (`pathSep`)

`R5SelectConfine.Facts.pathSep` (field 8, `take_last`): the label of every internal (non-boundary)
face of an even station slot is spelled by no elbowed odd stock label (`noOdd`) and no keyed port
(`noKeyed`).

* The internal faces carry the classes `intClasses` (`intCheck`, per even table; boundary faces as
  `R5SelectShapeFacts.boundary`, copied as `boundaryU`).
* Every internal class but `91, 92, 93` has a template beginning `c43-r1-BF0` and a head of
  `headsPE` (`evenHeadCheck`); every odd template and private entry (but the two `exc5` entries)
  begins `c43-r1-BF0` and a head of `headsPO`, or `c43-r1-FUP0`, `c43-r1-n`; the two lists are
  prefix-incomparable (`sepPEPO`). No keyed spelling begins with `c43-r1-BF<k>` and a head of
  `headsPE` (`SelectPathSep.keyedPath`, from the form of `spell`).
* Classes `91, 92, 93` (`…lo[e,e:k{0},0|1|2]]]`) are spelled exactly; the only odd or keyed
  spellings with their prefix are `…lo[e,e:kH.al,3]]]`, `…lo[e,e:kH.pa,3]]]`, which differ in the
  last comma-separated field (`lo_ne`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.SelectStoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.PassDriverSelect
open FamilySelectKeyedRouteStructural (Key Port)

/-! ## 1. Data -/

/-- The heads of the internal even path labels after `c43-r1-BF0` (all but `91, 92, 93`). -/
def headsPE : List (List Char) :=
  [[':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e'], nbChars ++ ['b', 'i', '[', 'e'],
    nbChars ++ ['b', 'r', 'a', 'n', 'c', 'h', '[', 'e'], nbChars ++ ['c', 'p', '[', 'e'],
    nbChars ++ ['d', '[', 'e'], nbChars ++ ['e'], nbChars ++ ['l', 'n', '[', 'e'],
    nbChars ++ ['n', 'p', '[', 'e'], nbChars ++ ['q', '[', 'e'],
    nbChars ++ ['r', 'e', 't', 'u', 'r', 'n', '[', 'e'], nbChars ++ ['s', 'a', '[', 'e'],
    nbChars ++ ['s', 't', 'o', 'r', 'e', '[', 'e'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e']]

/-- The heads of the odd spellings after `c43-r1-BF0`, separated from `headsPE`. -/
def headsPO : List (List Char) :=
  [[':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o'],
    [':', 'e', 'd', 'g', 'e', '[', 'h'], [':', 'e', 'd', 'g', 'e', '[', 'l'],
    [':', 'e', 'd', 'g', 'e', '[', 't'], [':', 'e', 'd', 'g', 'e', '[', 'w'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o'], nbChars ++ ['b', 'i', '[', 'o'],
    nbChars ++ ['b', 'r', 'a', 'n', 'c', 'h', '[', 'o'], nbChars ++ ['c', 'p', '[', 'o'],
    nbChars ++ ['d', '[', 'o'], nbChars ++ ['l', 'n', '[', 'o'], nbChars ++ ['l', 'o'],
    nbChars ++ ['n', 'p', '[', 'o'], nbChars ++ ['o'], nbChars ++ ['q', '[', 'o'],
    nbChars ++ ['r', 'e', 't', 'u', 'r', 'n', '[', 'o'], nbChars ++ ['s', 'a', '[', 'o'],
    nbChars ++ ['s', 't', 'o', 'r', 'e', '[', 'o'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o'],
    [':', 'r']]

/-- The classes on internal faces of the even station shapes. -/
def intClasses : List Nat :=
  [4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
    29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75,
    76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98,
    99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116,
    117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
    135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
    153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170,
    171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188,
    189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206,
    207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
    225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
    243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260,
    261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
    279, 280, 281, 282, 283, 284, 285, 286, 287]

/-! ## 2. Internal faces -/

/-- `R5SelectBondGraph.shapeLen`, verbatim. -/
def shapeLenU (b : Bool) : ℕ := if b then 124 else 128

/-- `R5SelectShapeFacts.boundary`, verbatim. -/
def boundaryU (b : Bool) (j : ℕ) (f : Direction 3) : Bool :=
  (j == 0 && f == zm) || (j == shapeLenU b - 1 && (f == yp || f == zp))

/-- Every non-boundary face of an even shape carries a class of `intClasses`. -/
def intCheck (D : Data) : Bool :=
  shapes.all fun bb => allIdx (fun j x => (directions 3).all fun q =>
    match (x : Slot).2.1.face q with
    | some f => boundaryU bb.1 j q || decide (f.1 ∈ intClasses)
    | none => true) 0 (D.slots bb.1 bb.2)

theorem intCheck_BF : intCheck BF.data = true := by decide +kernel
theorem intCheck_BF1e : intCheck BF1e.data = true := by decide +kernel
theorem intCheck_BF2e : intCheck BF2e.data = true := by decide +kernel
theorem intCheck_BF3e : intCheck BF3e.data = true := by decide +kernel

theorem int_class (D : Data) (hc : intCheck D = true) (bb bp : Bool) (j : ℕ) (y : Slot)
    (f : Direction 3) (c : ℕ) (A : List Sel) (hy : (D.slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hb : boundaryU bb j f = false) : c ∈ intClasses := by
  unfold intCheck at hc
  have hbb : (bb, bp) ∈ shapes := by cases bb <;> cases bp <;> simp [shapes]
  have h1 := allIdx_get _ 0 _ j y (List.all_eq_true.mp hc _ hbb) hy
  rw [Nat.zero_add] at h1
  have h2 := List.all_eq_true.mp h1 f (mem_directions f)
  simp only [hf, hb, Bool.false_or, decide_eq_true_eq] at h2
  exact h2

/-! ## 3. Head checks -/

/-- Every internal class but `91, 92, 93` has a `headsPE` head. -/
def evenHeadCheck : Bool :=
  intClasses.all fun c => decide (c ∈ [91, 92, 93]) ||
    match evenTemplates[c]? with
    | some e =>
      match Q6ECodebook.asciiDecode e.2.2.toByteArray.data.toList with
      | some cs => headListOK headsPE cs
      | none => false
    | none => false

theorem evenHeadCheck_ok : evenHeadCheck = true := by decide +kernel

theorem tmplHeadsPO : tmplHeadsOK true headsPO = true := by decide +kernel

theorem privHeadsPO : privHeadsOK true headsPO exc5 = true := by decide +kernel

theorem headsPE_noB : ∀ h ∈ headsPE, NoB (String.ofList h) := by decide +kernel
theorem headsPO_noB : ∀ h ∈ headsPO, NoB (String.ofList h) := by decide +kernel

theorem sepPEPO : ∀ a ∈ headsPE, ∀ b ∈ headsPO, ¬ b <+: a ∧ ¬ a <+: b := by decide +kernel

theorem sepPE5 : ∀ a ∈ headsPE, ¬ a <+: P5.toList ∧ ¬ P5.toList <+: a := by decide +kernel

/-- `c43-r1-BF<k>`, as characters. -/
def bfkChars (k : Fin 4) : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', digitChar k]

theorem toString_digit (k : Fin 4) : (toString k.val).toList = [digitChar k] := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

end Tile.Section4.U4.SelectStoreSpelling
