/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FProbeStems

/-!
# The combined PROBE/reset/CHAIN heads as character lists

`HL` is the list of the 57 heads `Tile.Construction.Family.ProbeTailFCombinedTransport.heads`
written as character lists, and `H_toList` checks it against the string heads (one kernel evaluation
of the 57 `String.toList`).  A literal stem is then separated from the heads by a comparison of
character lists (`sep_of_list`), which decodes only the stem.  The leaf tactic `fpl_stem_lit` closes
`Pre "literal"` this way (the pattern of `OwnedFamFHeadsL`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

/-- The combined heads as character lists. -/
def HL : List (List Char) :=
  [['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
      'e',',','l','o','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','l','n','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','i','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','c','p','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','r','a','n','c','h','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','q','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','d','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','a','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','t','o','r','e','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','n','p','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','j','o','g','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','d','r','o','p','[','o',',','o',':','k','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','o','d','d','-','r','e','p','a','i','r','[','o',',','o',':','k','P','R','O','B','E',
       '6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','r','e','t','u','r','n','[','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i',
       'd','g','e',',','o',',','o',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','o',',','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','o',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','o',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','c','o','n',
       't','i','n','u','e',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','t','e','r',
       'm','i','n','a','l',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','d','o','r',
       'm','a','n','t','-','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','l','o','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','l','n','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','i','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','c','p','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','b','r','a','n','c','h','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','q','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','d','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','a','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','s','t','o','r','e','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','n','p','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','j','o','g','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','e','v','e','n','-','d','r','o','p','[','e',',','e',':','k','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','o','d','d','-','r','e','p','a','i','r','[','e',',','e',':','k','P','R','O','B','E',
       '6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s',
       'e',',','r','e','t','u','r','n','[','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i',
       'd','g','e',',','e',',','e',':','k','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','e',',','P','R','O','B','E','6',
       '.'],
   ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','e',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','e',',','P','R','O','B',
       'E','6','.'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','e',',','c','o','n',
       't','i','n','u','e',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','e',',','t','e','r',
       'm','i','n','a','l',']'],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','e',',','d','o','r',
       'm','a','n','t','-','P','R','O','B','E','6','.'],
   ['c','4','3','-','r','1','-','e','d','g','e','[','t','a','i','l',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','l','o','w','e','r',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','w','e','s','t',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','h','e','a','d',','],
   ['c','4','3','-','r','1','-','e','d','g','e','[','b','r','i','d','g','e',','],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','t','a','i','l','-','f','o','r','k','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','l','o','w','e','r','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','w','e','s','t','-','i','n','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','a','r','r','i','v','e','['],
   ['c','4','3','-','r','1','-','r','e','s','e','t','-','u','p','p','e','r','['],
   ['c','4','3','-','r','1','-','r','2','-','p','o','r','t','[',']'],
   ['c','4','3','-','r','1','-','Q','6','S','E','R','-','w','o','r','k','i','n','g','-','r','e','s',
       'e','t','['],
   ['c','4','3','-','r','1','-','Q','6','S','E','R','-','p','e','r','i','o','d','i','c','-','r','e',
       't','u','r','n','['],
   ['c','4','3','-','r','1','-','Q','6','S','E','R','-','d','i','r','e','c','t','-','r','e','t','u',
       'r','n','['],
   ['c','4','3','-','r','1','-','Q','6','S','E','A','L','-','o','d','d','[']]

theorem H_toList : H.map String.toList = HL := by decide +kernel

/-- Prefix-incomparability with every head, on character lists. -/
def SepL (a : List Char) (L : List (List Char)) : Prop :=
  ∀ h ∈ L, ¬ a <+: h ∧ ¬ h <+: a

instance (a : List Char) (L : List (List Char)) : Decidable (SepL a L) := by
  unfold SepL; infer_instance

/-- Separation of a stem from the heads, read on character lists. -/
theorem sep_of_list {p : String} {a : List Char} (hp : p.toList = a) (hs : SepL a HL) :
    Sep p H := by
  intro h hh
  have hm : h.toList ∈ HL := by
    rw [← H_toList]
    exact List.mem_map_of_mem hh
  rw [hp]
  exact hs _ hm

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"`: the literal is written out as a character list in the elaborator,
its decoding is checked by the kernel, and the comparison with `HL` is decided. -/
elab "fpl_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Construction.Family.FProbe.Pre 1 do
    throwError "fpl_stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "fpl_stem_lit: not a literal: {arg}"
  let cs : Array (TSyntax `term) := s.toList.toArray.map fun c => ⟨Syntax.mkCharLit c⟩
  evalTactic (← `(tactic| exact Pre.intro (p := $(Syntax.mkStrLit s))
    (sep_of_list (a := [$cs,*]) (by decide +kernel) (by decide +kernel))
    (List.prefix_refl _)))

/-- `Pre` of a concatenation of literals: fold, then decide on character lists. -/
macro "fpl_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); fpl_stem_lit))

end Tile.Construction.Family.FProbe

#print axioms Tile.Construction.Family.FProbe.H_toList
#print axioms Tile.Construction.Family.FProbe.sep_of_list
