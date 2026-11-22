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
public import Tile.Construction.Race.Race55SourcePorts

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Race.Race55PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

private theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

private theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
    (ha : n < a.toList.length) (hb : n < b.toList.length)
    (hne : a.toList[n]? ≠ b.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (a ++ x) ≠
        Tile.Construction.Frames.Frozen.label k (b ++ y) := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((a ++ x) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    ((b ++ y) ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, String.append_assoc,
    prefix_char _ _ _ ha, prefix_char _ _ _ hb] at he
  exact hne he

private theorem rlab_append_ne_q (family : String) (args : List String)
    (extra : String) (j k : Fin 4) (tail : String)
    (hlen : 7 < ("c43-r1-" ++ family ++ "[").toList.length)
    (hchar : ("c43-r1-" ++ family ++ "[").toList[7]? ≠
      ("c43-r1-Q" : String).toList[7]?) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Labels.SourceSpell.rlab family
        args ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  simpa only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc] using
    (framed_prefix_ne ("c43-r1-" ++ family ++ "[") "c43-r1-Q"
      (String.intercalate "," args ++ "]" ++ extra) tail j k 7
      hlen (by decide) hchar)

/-- Every constructor uses one of g/r/n/e/R/w at character 7. The entire
constructor argument list and every appended suffix remain unconstrained. -/
theorem baseSpell_append_ne_q (b : Race55Source.BaseLabel) (extra : String)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Race55Source.baseSpell b ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  cases b <;> simp only [Race55Source.baseSpell, Tile.Construction.Labels.SourceSpell.chain]
  all_goals apply rlab_append_ne_q <;> decide

/-- Side and outer-frame tags cannot change the separating source character.
The source side, source frame, and query frame are independent. -/
theorem framed_spell_ne_q (g : Race55Source.Label) (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Race55Source.spell g) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  exact baseSpell_append_ne_q g.2 ("#side" ++ toString g.1.val) j k tail

end Tile.Construction.Race.Race55PrivateExclusion

#print axioms Tile.Construction.Race.Race55PrivateExclusion.baseSpell_append_ne_q
#print axioms Tile.Construction.Race.Race55PrivateExclusion.framed_spell_ne_q
