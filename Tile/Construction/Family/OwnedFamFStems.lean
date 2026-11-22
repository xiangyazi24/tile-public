/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedSplit
import Tile.Construction.Family.AlphabetPresenter
import Lean.Elab.Tactic
import Tile.Construction.Passes.Delay.StemClash

/-!
# Family `f` against the odd Q6SER heads: the stem predicate and its leaf tactic

`H = ln0H :: Hrest` is the head list of the odd typed Q6SER station labels other than the launch
port (`Tile.Construction.Family.OwnedSplit`).  `Stem ℓ`: the label `ℓ` begins with a literal `p`
that is prefix-incomparable with every head of `H` (`Tile.Construction.Family.OwnedCore.Sep p H`);
such a label is outside `HeadIn H` (`Stem.not_headIn`), and stems survive appending on the right
(`Stem.append`).

The stems of the family are a grammar. A base station stem is
`northBase ++ port ++ "[" ++ tail` with `port` one of the 14
`Tile.Construction.Passes.Delay.StemClash.northPorts` and `tail` one of `tails` (parity `e`, or
parity `o` and the first letter of a state root other than `Q6SER`); every head is `northBase ++
port ++ "[o,o:kQ" ++ …` or one of the 28 heads `hOther`, which clash with `northBase` (`H_cover`).
So a base stem separates from every head by its port word (the ports are prefix-free) or, at the
same port, by its tail, which clashes with `o,o:kQ`
(`Tile.Construction.Passes.Delay.StemClash.sep_cover_north`): no table over stems and heads. The
other 37 stems (guide, edge, reset, bridge, shear, the excursion label) are the literal list
`fRest`; each clashes with `northBase` and with the heads `hOther` (`fRest_sep`, by
`stem_sep_cover`). One stem, `fHead`, is checked against the heads directly (`fHead_sep`).

`stem_lit` closes `Pre "literal"`: it reads the literal's port and tail (or finds its stem in
`fRest`) in the elaborator, and emits `sep_cover_north` (or `fRest_sep`) with the one
decided prefix fact between two literals. It reads definitions at default transparency, also
inside the `with_reducible` blocks of its consumers.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedSplit

/-- The odd Q6SER heads other than the launch port. -/
abbrev H : List String := ln0H :: Hrest

/-- What follows `port[` in a base stem: parity `e`, or parity `o` and the first letter of a
state root other than `Q6SER` (`T` for `TRV`/`TDM.`/`TDN.`, `D` for `DLY.`, `L` for `LFT`). -/
def tails : List String := ["e", "o,o:kT", "o,o:kD", "o,o:kL"]

/-- What follows `port[` in every base head: parity `o` and the root letter `Q`. -/
def qL : List Char := ['o', ',', 'o', ':', 'k', 'Q']

/-- The heads that are not base station labels. -/
def hOther : List String :=
  ["c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

/-- Every head is a base label `northBase ++ port ++ "[o,o:kQ" ++ …` or a head of `hOther`
(which clashes with `northBase`): one Boolean check over the heads
(`Tile.Construction.Passes.Delay.StemClash.cover_of_check`). -/
theorem H_cover : Tile.Construction.Passes.Delay.StemClash.NorthCover [qL] hOther H := by
    north_cover

/-- The other stems (guide, edge, reset, bridge, shear, the excursion label): a literal list. -/
def fRest : List String :=
  ["c43-r1-north[north17[bridge,e",
   "c43-r1-guide-in[e",
   "c43-r1-edge[guide,e",
   "c43-r1-guide-fork[e",
   "c43-r1-reset-start[e",
   "c43-r1-north[north17[bridge,o,o:kT",
   "c43-r1-guide-in[o,T",
   "c43-r1-edge[guide,o,T",
   "c43-r1-guide-fork[o,T",
   "c43-r1-north[north17[bridge,o,o:kD",
   "c43-r1-guide-in[o,D",
   "c43-r1-edge[guide,o,D",
   "c43-r1-guide-fork[o,D",
   "c43-r1-north[north17[bridge,o,o:kL",
   "c43-r1-guide-in[o,L",
   "c43-r1-edge[guide,o,L",
   "c43-r1-guide-fork[o,L",
   "c43-r1-reset-start[o,T",
   "c43-r1-reset-start[o,D",
   "c43-r1-reset-start[o,L",
   "c43-r1-reset-start[o,I",
   "c43-r1-reset-start[o,Q6SER-l",
   "c43-r1-reset-start[o,dormant-b",
   "c43-r1-reset-start[o,dormant-T",
   "c43-r1-reset-start[o,dormant-L",
   "c43-r1-edge[t",
   "c43-r1-edge[l",
   "c43-r1-edge[w",
   "c43-r1-edge[h",
   "c43-r1-edge[d",
   "c43-r1-reset-t",
   "c43-r1-reset-l",
   "c43-r1-reset-w",
   "c43-r1-reset-a",
   "c43-r1-reset-u",
   "c43-r1-shear[",
   "UNUSED-EXCURSION-LABEL"]

theorem fRest_sep : ∀ p ∈ fRest, Sep p H := by stem_sep_cover H_cover

/-- The base stem of the `lo` HEAD labels: its tail `o,o:kQ6SER.HEAD,` shares `o,o:kQ` with the
heads and differs from the `lo` heads only after `Q6SER.`, so it is checked against the heads
directly. -/
def fHead : List String := ["c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,"]

theorem fHead_sep : ∀ p ∈ fHead, Sep p H := by stem_sep

/-- `ℓ` has a literal prefix separated from every head of `H`. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

/-- `ℓ` begins with a literal stem separated from every head of `H`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p H ∧ ℓ = p ++ rest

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

/-- **A stemmed label is outside the odd Q6SER namespace.** -/
theorem Stem.not_headIn {ℓ : String} (h : Stem ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

/-- Append closure available to the source-grammar proofs without changing the legacy provider. -/
theorem Pre.extend {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

theorem Pre.of_sep {p : String} (hp : Sep p H) : Pre p :=
  Pre.intro hp (List.prefix_refl _)

/-- Parity and source state-root constructors of a separating north stem. -/
inductive StemTail where
  | even | travel | delay | lift

def StemTail.word : StemTail → String
  | .even => "e"
  | .travel => "o,o:kT"
  | .delay => "o,o:kD"
  | .lift => "o,o:kL"

private theorem stemTail_clash (tail : StemTail) :
    ∀ q ∈ [qL], Tile.Construction.Passes.Delay.StemClash.Clash tail.word.toList q = true := by
  cases tail <;> decide

theorem Pre.north {w : String} (hw : w ∈ Tile.Construction.Passes.Delay.StemClash.northPorts)
    (tail : StemTail) :
    Pre (Tile.Construction.Passes.Delay.StemClash.northBase ++ w ++ "[" ++ tail.word) := by
  apply Pre.of_sep
  apply Tile.Construction.Passes.Delay.StemClash.sep_cover_north H_cover
    (w := w.toList) (List.mem_map_of_mem hw) _ (t := tail.word.toList)
  · simp only [String.toList_append,
      show ("[" : String).toList = ['['] from rfl,
      List.append_assoc, List.singleton_append]
  · exact stemTail_clash tail

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"`: a base station label by its port and tail (`sep_cover_north`), any
other by its stem in `fRest` (`fRest_sep`); then the decided prefix fact between two literals. -/
elab "stem_lit" : tactic => withMainContext <| withTransparency .default do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Construction.Family.OwnedFamF.Pre 1 do
    throwError "stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "stem_lit: not a literal: {arg}"
  let some b :=
      getStringValue? (← whnf (mkConst ``Tile.Construction.Passes.Delay.StemClash.northBase))
    | throwError "stem_lit: base"
  let ports ← Tile.Construction.Passes.Delay.StemClash.literalStrings
      (mkConst ``Tile.Construction.Passes.Delay.StemClash.northPorts)
  let tails ← Tile.Construction.Passes.Delay.StemClash.literalStrings (mkConst ``tails)
  if b.toList.isPrefixOf s.toList then
    let r := s.toList.drop b.length
    for (w, i) in ports.zipIdx do
      if (w.toList ++ ['[']).isPrefixOf r then
        let r' := r.drop (w.length + 1)
        for tl in tails do
          if tl.toList.isPrefixOf r' then
            let p := b ++ w ++ "[" ++ tl
            -- the port's membership by its position in `northPorts` (no decoding of the list)
            let mut mem ← `(List.Mem.head _)
            for _ in [0:i] do
              mem ← `(List.Mem.tail _ $mem)
            evalTactic (← `(tactic| exact Pre.intro
              (Tile.Construction.Passes.Delay.StemClash.sep_cover_north H_cover
                  (w := $(Syntax.mkStrLit w).toList)
                (List.mem_map_of_mem $mem)
                $(Syntax.mkStrLit p) (t := $(Syntax.mkStrLit tl).toList)
                (by decide +kernel) (by decide +kernel))
              (by decide)))
            return
  for (tbl, sep) in [(``fRest, mkIdent ``fRest_sep), (``fHead, mkIdent ``fHead_sep)] do
    let table ← Tile.Construction.Passes.Delay.StemClash.literalStrings (mkConst tbl)
    if let some k := table.findIdx? (fun p => p.isPrefixOf s) then
      let mut mem ← `(List.Mem.head _)
      for _ in [0:k] do
        mem ← `(List.Mem.tail _ $mem)
      evalTactic (← `(tactic| exact Pre.intro ($sep _ $mem) (by decide)))
      return
  throwError "NOSTEM {s}"

/-- `Pre` of a concatenation of literals: fold, then look up. -/
macro "pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); stem_lit))

/-- Peel a left-associated spelling down to a head literal that has a stem. -/
macro "np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by stem_lit) | apply Stem.append))

/-- Fold the literal pieces of an unfolded spelling and peel. -/
macro "fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); np_stem_tac))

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

end Tile.Construction.Family.OwnedFamF

#print axioms Tile.Construction.Family.OwnedFamF.Stem.lit
#print axioms Tile.Construction.Family.OwnedFamF.Stem.not_headIn
#print axioms Tile.Construction.Family.OwnedFamF.intercalate_head2
