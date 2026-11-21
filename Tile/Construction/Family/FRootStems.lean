/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailChainPrivateClass
import Tile.Construction.Family.AlphabetPresenter
import Tile.Construction.Family.ProbeTailFSourceTransport
import Lean.Elab.Tactic

/-!
# Family `f`: every face label begins with one of six coarse roots (target-independent)

Every face label of the five F components (TRV, DELAY, LFT, TDM, TDN) begins with one of six
coarse roots (`fRoots`): `c43-r1-north[`, `c43-r1-guide-`, `c43-r1-edge[`, `c43-r1-reset-`,
`c43-r1-shear[` and the unused excursion literal.  `Stem ℓ` says exactly that.  Unlike the
earlier per-target walks (`Tile.Construction.Family.FChain`, `Tile.Construction.Family.CensusF`, `Tile.Construction.Family.FCentreFree`, …), the predicate
does not mention a target namespace: a separation from any head list `H` follows from six
literal comparisons (`Stem.not_headIn_of`), so this walk serves every later target.

The component walks (`Tile.Construction.Family.FRootTrv`, `…Tdm`, `…Tdn`, `…Lft`) are the walks of
`Tile.Construction.Family.FChain*` with this leaf predicate; `fr_stem_lit` closes `Pre "literal"` by finding the
root of the literal in the elaborator and emitting one decided prefix fact.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FRoot

open Tile.Construction.Family.OwnedCore

/-- The coarse roots of the F alphabet. -/
def fRoots : List String :=
  ["c43-r1-north[", "c43-r1-guide-", "c43-r1-edge[", "c43-r1-reset-", "c43-r1-shear[",
   "UNUSED-EXCURSION-LABEL"]

theorem sep_0 : "c43-r1-north[" ∈ fRoots := List.Mem.head _
theorem sep_1 : "c43-r1-guide-" ∈ fRoots := List.Mem.tail _ (List.Mem.head _)
theorem sep_2 : "c43-r1-edge[" ∈ fRoots := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
theorem sep_3 : "c43-r1-reset-" ∈ fRoots :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
theorem sep_4 : "c43-r1-shear[" ∈ fRoots :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
theorem sep_5 : "UNUSED-EXCURSION-LABEL" ∈ fRoots :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)))))

/-- `ℓ` has a root of the F alphabet as a literal prefix. -/
def Pre (ℓ : String) : Prop := ∃ p, p ∈ fRoots ∧ p.toList <+: ℓ.toList

theorem Pre.intro {p ℓ : String} (hs : p ∈ fRoots) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

/-- `ℓ` begins with a root of the F alphabet. -/
def Stem (ℓ : String) : Prop := ∃ p rest, p ∈ fRoots ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.pre {ℓ : String} (h : Stem ℓ) : Pre ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- **A rooted label is outside every namespace whose heads all separate from the six roots.** -/
theorem Stem.not_headIn_of {H : List String} (hsep : ∀ p ∈ fRoots, Sep p H) {ℓ : String}
    (h : Stem ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"`: find a root that is a prefix of the literal and emit the decided
prefix fact with the membership `sep_k` of that root. -/
elab "fr_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Construction.Family.FRoot.Pre 1 do
    throwError "fr_stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "fr_stem_lit: not a literal: {arg}"
  let table : Array String := #["c43-r1-north[", "c43-r1-guide-", "c43-r1-edge[",
    "c43-r1-reset-", "c43-r1-shear[", "UNUSED-EXCURSION-LABEL"]
  let some k := table.findIdx? (fun p => p.isPrefixOf s) | throwError "NOSTEM {s}"
  let nm := Name.mkStr `_root_.Tile.Construction.Family.FRoot s!"sep_{k}"
  evalTactic (← `(tactic| exact Pre.intro $(mkIdent nm) (by decide)))

/-- `Pre` of a concatenation of literals: fold, then look up. -/
macro "fr_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); fr_stem_lit))

/-- Peel a left-associated spelling down to a head literal that has a root. -/
macro "fr_np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by fr_stem_lit) | apply Stem.append))

/-- Fold the literal pieces of an unfolded spelling and peel. -/
macro "fr_fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); fr_np_stem_tac))

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc, String.append_assoc,
    String.append_assoc]⟩

end Tile.Construction.Family.FRoot

#print axioms Tile.Construction.Family.FRoot.Stem.lit
#print axioms Tile.Construction.Family.FRoot.Stem.not_headIn_of
