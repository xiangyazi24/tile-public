/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.GateKinds
public import Tile.Construction.Select.KeyedSep
import all Tile.Construction.Select.Generated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Init.Data.Repr

@[expose] public section


/-!
# Internal even path labels are spelled by no odd tile and no keyed port (`pathSep`)

`Tile.Construction.Select.Confine.Facts.pathSep` (field 8, `take_last`): the label of every internal
(non-boundary) face of an even station slot is spelled by no elbowed odd stock label (`noOdd`) and
no keyed port (`noKeyed`).

* The internal faces carry the classes `intClasses` (`intCheck`, per even table; boundary faces as
  `Tile.Construction.Select.ShapeFacts.boundary`, copied as `boundaryU`).
* Every internal class but `91, 92, 93` has a template beginning `c43-r1-BF0` and a head of
  `headsPE` (`evenHeadCheck`); every odd template and private entry (but the two `exc5` entries)
  begins `c43-r1-BF0` and a head of `headsPO`, or `c43-r1-FUP0`, `c43-r1-n`; the two lists are
  prefix-incomparable (`sepPEPO`). No keyed spelling begins with `c43-r1-BF<k>` and a head of
  `headsPE` (`Tile.Construction.Select.PathSep.keyedPath`, from the form of `spell`).
* Classes `91, 92, 93` (`…lo[e,e:k{0},0|1|2]]]`) are spelled exactly; the only odd or keyed
  spellings with their prefix are `…lo[e,e:kH.al,3]]]`, `…lo[e,e:kH.pa,3]]]`, which differ in the
  last comma-separated field (`lo_ne`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectSpelling
open Tile.Construction.Select.Select
open Tile.Construction.Family.SelectKeyedRoute (Key Port)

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
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd',
        'g', 'e', ',', 'e']]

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
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd',
        'g', 'e', ',', 'o'],
    [':', 'r']]

/-- The classes on internal faces of the even station shapes: every class in `[4, 288)` except
`5` (the `t` face) and `37` (the key face), in increasing order. -/
def intClasses : List Nat :=
  (List.range 288).filter fun c => 4 ≤ c ∧ c ≠ 5 ∧ c ≠ 37

/-! ## 2. Internal faces -/

/-- `Tile.Construction.Select.BondGraph.shapeLen`, verbatim. -/
def shapeLenU (b : Bool) : ℕ := if b then 124 else 128

/-- `Tile.Construction.Select.ShapeFacts.boundary`, verbatim. -/
def boundaryU (b : Bool) (j : ℕ) (f : Direction 3) : Bool :=
  (j == 0 && f == zm) || (j == shapeLenU b - 1 && (f == yp || f == zp))

/-! The tables of sides `1`, `2`, `3` have the shapes of `BF`. -/

/-! ## 3. Head checks -/

/-- Every internal class but `91, 92, 93` has a `headsPE` head. -/
def evenHeadCheck : Bool :=
  intClasses.all fun c => decide (c ∈ [91, 92, 93]) ||
    match evenTemplates[c]? with
    | some e =>
      match Tile.Construction.Prefix.Q6ECodebook.asciiDecode e.2.2.toByteArray.data.toList with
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

end Tile.Construction.Select.StoreSpelling
