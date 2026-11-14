/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Complete all-face private-query exclusion for the actual RACE55 source family.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No stock enumeration is used.
-/
module
public import Tile.Section4.U4.Race55SourcePorts

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.U4.Race55PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

private theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

private theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
    (ha : n < a.toList.length) (hb : n < b.toList.length)
    (hne : a.toList[n]? ≠ b.toList[n]?) :
    FrozenFrames.label j (a ++ x) ≠ FrozenFrames.label k (b ++ y) := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((a ++ x) ++ FrozenFrames.suffix j).toList[n]? =
    ((b ++ y) ++ FrozenFrames.suffix k).toList[n]? at he
  rw [String.append_assoc, String.append_assoc,
    prefix_char _ _ _ ha, prefix_char _ _ _ hb] at he
  exact hne he

private theorem rlab_append_ne_q (family : String) (args : List String)
    (extra : String) (j k : Fin 4) (tail : String)
    (hlen : 7 < ("c43-r1-" ++ family ++ "[").toList.length)
    (hchar : ("c43-r1-" ++ family ++ "[").toList[7]? ≠
      ("c43-r1-Q" : String).toList[7]?) :
    FrozenFrames.label j (SourceSpell.rlab family args ++ extra) ≠
      FrozenFrames.label k ("c43-r1-Q" ++ tail) := by
  simpa only [SourceSpell.rlab, SourceSpell.lab, String.append_assoc] using
    (framed_prefix_ne ("c43-r1-" ++ family ++ "[") "c43-r1-Q"
      (String.intercalate "," args ++ "]" ++ extra) tail j k 7
      hlen (by decide) hchar)

/-- Every constructor uses one of g/r/n/e/R/w at character 7. The entire
constructor argument list and every appended suffix remain unconstrained. -/
theorem baseSpell_append_ne_q (b : Race55Source.BaseLabel) (extra : String)
    (j k : Fin 4) (tail : String) :
    FrozenFrames.label j (Race55Source.baseSpell b ++ extra) ≠
      FrozenFrames.label k ("c43-r1-Q" ++ tail) := by
  cases b <;> simp only [Race55Source.baseSpell, SourceSpell.chain]
  all_goals apply rlab_append_ne_q <;> decide

/-- Side and outer-frame tags cannot change the separating source character.
The source side, source frame, and query frame are independent. -/
theorem framed_spell_ne_q (g : Race55Source.Label) (j k : Fin 4) (tail : String) :
    FrozenFrames.label j (Race55Source.spell g) ≠
      FrozenFrames.label k ("c43-r1-Q" ++ tail) := by
  exact baseSpell_append_ne_q g.2 ("#side" ++ toString g.1.val) j k tail

/-- The actual source-role face language excludes every private Q query. -/
theorem allows_ne_q (j k : Fin 4) (d : Direction 3) (tail : String) :
    ¬ Race55Source.allows j d (FrozenFrames.label k ("c43-r1-Q" ++ tail)) := by
  rintro ⟨g, _, he⟩
  exact framed_spell_ne_q g j k tail he

/-- Complete actual RACE55 family, with arbitrary physical and query frames.
This consumes the production generator-language contract, not a stock census. -/
theorem race55_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (FrozenFrames.family j Race55Source.stringFamily).fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  exact Family.fibre_eq_empty_of_faceLabelsIn (Race55Source.framed_faces j)
    d _ (allows_ne_q j k d tail)

/-- The original, unwrapped frame-zero catalog branch is covered directly. -/
theorem race55_zero_fibre_empty (k : Fin 4) (d : Direction 3) (tail : String) :
    Race55Source.stringFamily.fibre d
      (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  exact Family.fibre_eq_empty_of_faceLabelsIn Race55Source.string_faces_zero
    d _ (allows_ne_q 0 k d tail)

end Tile.Section4.U4.Race55PrivateExclusion

#print axioms Tile.Section4.U4.Race55PrivateExclusion.baseSpell_append_ne_q
#print axioms Tile.Section4.U4.Race55PrivateExclusion.framed_spell_ne_q
#print axioms Tile.Section4.U4.Race55PrivateExclusion.allows_ne_q
#print axioms Tile.Section4.U4.Race55PrivateExclusion.race55_fibre_empty
#print axioms Tile.Section4.U4.Race55PrivateExclusion.race55_zero_fibre_empty
