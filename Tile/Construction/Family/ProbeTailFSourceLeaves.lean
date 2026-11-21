/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailFSourceExclusion

/-! Whole suffix facts for keyed and mode-tagged F source labels. These
facts inspect only the final literal key, never a generator inventory. -/
set_option autoImplicit false
namespace Tile.Construction.Family.ProbeTailFSourceLeaves
open Tile.Construction.Family.ProbeTailOwnStrings
open Tile.Construction.Family.ProbeTailFSourceExclusion
open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- A suffix whose penultimate character is not F and whose last character
is not a closing bracket gives the mixed branch for any preceding string. -/
theorem suffix_sourceOK (H : List String) (a b : String)
    (hlen : 2 ≤ b.toList.length) (hp : penult b ≠ some 'F')
    (hl : lastChar b ≠ some ']') : SourceOK H (a ++ b) := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg penult he
    rw [penult_append a hlen, penult_label hj] at hh
    exact hp hh
  · intro hc
    change lastChar (a ++ b) = some ']' at hc
    have hne : b.toList ≠ [] := by
      intro he
      rw [he] at hlen
      simp at hlen
    rw [lastChar_append a hne] at hc
    exact hl hc

/-- Mode-ending source labels are unframed and nonclosed, independently of
all text before the mode character. -/
theorem mode_sourceOK (H : List String) (s : String)
    (hm : lastChar s = some 'D' ∨ lastChar s = some 'T') : SourceOK H s := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg lastChar he
    rw [lastChar_label hj] at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;>
      fin_cases j <;> simp [digit] at hh hj
  · intro hc
    change lastChar s = some ']' at hc
    rcases hm with hm | hm <;> rw [hm] at hc <;> cases hc

end Tile.Construction.Family.ProbeTailFSourceLeaves
#print axioms Tile.Construction.Family.ProbeTailFSourceLeaves.suffix_sourceOK
#print axioms Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK
