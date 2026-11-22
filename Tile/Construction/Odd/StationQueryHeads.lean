/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived private CHAIN query exclusion for Z10B odd stations.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No stock enumeration is used.
-/
module
public import Tile.Construction.Frames.Frozen

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

#check Tile.Construction.Frames.Frozen.label

/-- The four exact installed CHAIN query heads. This helper does not replace
any production label type, tile generator, or family. -/
inductive QueryHead where
  | workingReset | periodicReturn | directReturn | oddSeal

def QueryHead.text : QueryHead → String
  | .workingReset => "c43-r1-Q6SER-working-reset["
  | .periodicReturn => "c43-r1-Q6SER-periodic-return["
  | .directReturn => "c43-r1-Q6SER-direct-return["
  | .oddSeal => "c43-r1-Q6SEAL-odd["

def QueryHead.qtail : QueryHead → String
  | .workingReset => "6SER-working-reset["
  | .periodicReturn => "6SER-periodic-return["
  | .directReturn => "6SER-direct-return["
  | .oddSeal => "6SEAL-odd["

#check QueryHead.text
#check QueryHead.qtail

theorem QueryHead.text_eq_qprefix (q : QueryHead) :
    q.text = "c43-r1-Q" ++ q.qtail := by
  cases q <;> rfl

#print axioms QueryHead.text_eq_qprefix

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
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

#print axioms framed_prefix_ne

/-- Literal prefix categories proved from the production serializer below. -/
inductive SpellingHead where
  | north | down | guide | reset | edge | ser | double | seal

def SpellingHead.text : SpellingHead → String
  | .north => "c43-r1-n"
  | .down => "z"
  | .guide => "c43-r1-g"
  | .reset => "c43-r1-r"
  | .edge => "c43-r1-e"
  | .ser => "c43-r1-Q6SER["
  | .double => "c43-r1-Q6SER-double-"
  | .seal => "c43-r1-Q6SEAL-mark["

def SpellingHead.cut (h : SpellingHead) (q : QueryHead) : Nat :=
  match h with
  | .down => 0
  | .ser => match q with
    | .oddSeal => 11
    | _ => 12
  | .double => match q with
    | .oddSeal => 11
    | .directReturn => 14
    | _ => 13
  | .seal => match q with
    | .oddSeal => 14
    | _ => 11
  | _ => 7

def spellingHeadSepCheck (h : SpellingHead) (q : QueryHead) : Bool :=
  decide (h.cut q < h.text.toList.length ∧
    h.cut q < q.text.toList.length ∧
    h.text.toList[h.cut q]? ≠ q.text.toList[h.cut q]?)

#check spellingHeadSepCheck

theorem spellingHeadSepCheck_true (h : SpellingHead) (q : QueryHead) :
    spellingHeadSepCheck h q = true := by
  cases h <;> cases q <;> decide

theorem spellingHead_separates (h : SpellingHead) (q : QueryHead) :
    h.cut q < h.text.toList.length ∧
      h.cut q < q.text.toList.length ∧
      h.text.toList[h.cut q]? ≠ q.text.toList[h.cut q]? :=
  of_decide_eq_true (spellingHeadSepCheck_true h q)

#print axioms spellingHeadSepCheck_true
#print axioms spellingHead_separates

end Tile.Construction.Odd.StationPrivateExclusion
