/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16/F17 base: the record of a path in `PU` (ANSWER-d8 §15 L3, verbatim)

`MW17.Record S m P` is the interface between F13 (one record per path, produced from L1/L2/VIS)
and F16/F17 (Claim U, Lemmas T, N, S, Theorem C).  The fields are R0-R4 (`vis`, `encl`, `low`,
`same`, `turn`, `cut`), R6 (`full`) and R4w (`clear`, through `SeedClearOf`).
-/

namespace MW17

open Tile Tile.ATAM

variable {Label : Type*} [DecidableEq Label]

/-- no unit horizontal grid edge with an endpoint in the seed has doubled midpoint abscissa x2 -/
def SeedClearOf (S : System 2 Label) (x2 : ℤ) : Prop :=
  ∀ q, S.seed q ≠ none → 2 * q 0 + 1 ≠ x2 ∧ 2 * q 0 - 1 ≠ x2

structure Record (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) where
  s : Side
  k : ℕ
  D : List (PTile Label)
  vis   : VisibleOnEllIn S m P s
  encl  : EnclosingBranch S m P k D
  low   : NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast)
  same  : SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P
  turn  : ∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
            HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
            TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (P.take (k + 1) ++ D) →
            ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
              LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P
  cut   : VSide P s k ∧
            (match s with | .plus => ell2 S m < mid2 P k 0 | .minus => mid2 P k 0 < ell2 S m)
  full  : Visible (P.take (k + 1) ++ D) k
  clear : ∀ x2 : ℤ, (match s with
            | .plus  => ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0
            | .minus => mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m) → SeedClearOf S x2

end MW17
