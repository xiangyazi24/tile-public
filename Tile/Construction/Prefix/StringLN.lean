/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StationRouteReceivers
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-! Targeted LN spelling classification for the existing String inventory.
No global spelling injectivity or state-name decoding is needed: equality
of the two LN port spellings determines the physical String LN tile. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.StringLN
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

/-- Reading a fixed prefix never evaluates the symbolic suffix. -/
private theorem prefix_char (k : Nat) (pre tail : String) (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

private theorem suffix_char (k : Nat) (head tail : String)
    (hk : k < tail.toList.reverse.length) :
    (head ++ tail).toList.reverse[k]? = tail.toList.reverse[k]? := by
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left hk]

private theorem prefixes_ne (k : Nat) (a b x y : String)
    (ha : k < a.toList.length) (hb : k < b.toList.length)
    (hne : a.toList[k]? ≠ b.toList[k]?) : a ++ x ≠ b ++ y := by
  intro h
  have hc := congrArg (fun text : String => text.toList[k]?) h
  rw [prefix_char k a x ha, prefix_char k b y hb] at hc
  exact hne hc

private theorem wrap_eq (l : Label) :
    labelSpell (.downDown l) = "z9-down[z9-down[" ++ labelSpell l ++ "]]" := rfl

private theorem wrap_inj {a b : Label}
    (h : labelSpell (.downDown a) = labelSpell (.downDown b)) :
    labelSpell a = labelSpell b := by
  change ("z9-down[z9-down[" ++ labelSpell a) ++ "]]" =
    ("z9-down[z9-down[" ++ labelSpell b) ++ "]]" at h
  exact (String.append_right_inj "z9-down[z9-down[").mp
    ((String.append_left_inj "]]").mp h)

private theorem closing_brackets : "]" ++ "]]" = "]]]" := by decide

private theorem ln_render (p : Parity) (s : State) (i : Fin 2) :
    labelSpell (.north (.ln p s i)) = "c43-r1-north[north17[base,ln[" ++
      (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString i.val ++ "]]]") := by
  change ("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString i.val ++ "]") ++
    "]]") = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from by decide]
  simp only [String.append_assoc, closing_brackets]

private theorem ln_true_render (s : State) (i : Fin 2) :
    labelSpell (.north (.ln true s i)) =
      ("c43-r1-north[north17[base,ln[o,o:k" ++ sourceName s) ++
        ("," ++ toString i.val ++ "]]]") := by
  rw [ln_render]
  change ("c43-r1-north[north17[base,ln[" ++
    ("o" ++ "," ++ ("o" ++ ":k" ++ sourceName s) ++ "," ++ toString i.val ++ "]]]")) = _
  rw [show "c43-r1-north[north17[base,ln[o,o:k" =
    "c43-r1-north[north17[base,ln[" ++ "o" ++ "," ++ "o" ++ ":k" from by decide]
  simp only [String.append_assoc]

/-- Each semantic constructor supplies a short literal prefix. A non-LN
constructor differs from the LN prefix before any state or index payload. -/
private theorem spelling_prefix (l : Label) :
    ∃ pre tail : String, labelSpell l = pre ++ tail ∧
      0 < pre.toList.length ∧
      pre.toList[0]? = (match l with | .downDown _ => some 'z' | _ => some 'c') ∧
      (lnKey l = none → ∃ k : Nat, k < pre.toList.length ∧
        k < "c43-r1-north[north17[base,ln[".toList.length ∧
        pre.toList[k]? ≠ "c43-r1-north[north17[base,ln[".toList[k]?) := by
  cases l with
  | north port =>
      cases port with
      | lo p s n =>
          refine ⟨"c43-r1-north[north17[base,lo[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              toString n ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,lo[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("lo[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ toString n ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,lo[" =
              "c43-r1-north[north17[base," ++ "lo[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨27, by decide, by decide, by decide⟩
      | ln p s n =>
          refine ⟨"c43-r1-north[north17[base,ln[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              toString n.val ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,ln[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("ln[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ toString n.val ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,ln[" =
              "c43-r1-north[north17[base," ++ "ln[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro h
            change (some _ : Option (Parity × State × Fin 2)) = none at h
            cases h
      | bi p s =>
          refine ⟨"c43-r1-north[north17[base,bi[", (paritySpell p ++ "," ++ stateSpell p s ++
              "]]]"), ?_, by decide, (by change "c43-r1-north[north17[base,bi[".toList[0]? =
                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("bi[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,bi[" =
              "c43-r1-north[north17[base," ++ "bi[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | cp p s =>
          refine ⟨"c43-r1-north[north17[base,cp[", (paritySpell p ++ "," ++ stateSpell p s ++
              "]]]"), ?_, by decide, (by change "c43-r1-north[north17[base,cp[".toList[0]? =
                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("cp[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,cp[" =
              "c43-r1-north[north17[base," ++ "cp[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | branch p s b =>
          refine ⟨"c43-r1-north[north17[base,branch[", (paritySpell p ++ "," ++ stateSpell p s ++
              "," ++ bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,branch[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("branch[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,branch[" =
              "c43-r1-north[north17[base," ++ "branch[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | q p s b =>
          refine ⟨"c43-r1-north[north17[base,q[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,q[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("q[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,q[" =
              "c43-r1-north[north17[base," ++ "q[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | d p s b =>
          refine ⟨"c43-r1-north[north17[base,d[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,d[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("d[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,d[" =
              "c43-r1-north[north17[base," ++ "d[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | sa p s b =>
          refine ⟨"c43-r1-north[north17[base,sa[", (paritySpell p ++ "," ++ stateSpell p s ++ "," ++
              bitSpell b ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,sa[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("sa[" ++ paritySpell p ++ "," ++
              stateSpell p s ++ "," ++ bitSpell b ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,sa[" =
              "c43-r1-north[north17[base," ++ "sa[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | store tr edge =>
          refine ⟨"c43-r1-north[north17[base,store[", (transitionSpell tr ++ "," ++
              storeEdgeSpell edge ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,store[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("store[" ++ transitionSpell tr ++ "," ++
              storeEdgeSpell edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,store[" =
              "c43-r1-north[north17[base," ++ "store[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | northPath tr edge =>
          refine ⟨"c43-r1-north[north17[base,np[", (transitionSpell tr ++ "," ++ toString edge ++
              "]]]"), ?_, by decide, (by change "c43-r1-north[north17[base,np[".toList[0]? =
                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("np[" ++ transitionSpell tr ++ "," ++
              toString edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,np[" =
              "c43-r1-north[north17[base," ++ "np[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | evenJog tr edge =>
          refine ⟨"c43-r1-north[north17[base,even-jog[", (transitionSpell tr ++ "," ++
              toString edge.val ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,even-jog[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("even-jog[" ++ transitionSpell tr ++ "," ++
              toString edge.val ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,even-jog[" =
              "c43-r1-north[north17[base," ++ "even-jog[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | evenDrop tr edge =>
          refine ⟨"c43-r1-north[north17[base,even-drop[", (transitionSpell tr ++ "," ++
              toString edge.val ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,even-drop[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("even-drop[" ++ transitionSpell tr ++ "," ++
              toString edge.val ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,even-drop[" =
              "c43-r1-north[north17[base," ++ "even-drop[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | oddRepair tr edge =>
          refine ⟨"c43-r1-north[north17[base,odd-repair[", (transitionSpell tr ++ "," ++
              toString edge ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,odd-repair[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("odd-repair[" ++ transitionSpell tr ++ "," ++
              toString edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,odd-repair[" =
              "c43-r1-north[north17[base," ++ "odd-repair[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | returnPath tr edge =>
          refine ⟨"c43-r1-north[north17[base,return[", (transitionSpell tr ++ "," ++
              toString edge ++ "]]]"), ?_, by decide,
              (by change "c43-r1-north[north17[base,return[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[base," ++ ("return[" ++ transitionSpell tr ++ "," ++
              toString edge ++ "]") ++ "]]") = _
            rw [show "c43-r1-north[north17[base,return[" =
              "c43-r1-north[north17[base," ++ "return[" from by decide]
            simp only [String.append_assoc, closing_brackets]
          · intro _
            exact ⟨26, by decide, by decide, by decide⟩
      | bridge tr number outgoing =>
          refine ⟨"c43-r1-north[north17[bridge,", (transitionSpell tr ++ "," ++
              toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"),
              ?_, by decide, (by change "c43-r1-north[north17[bridge,".toList[0]? =
                                  some 'c'; decide), ?_⟩
          · change ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
              toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨22, by decide, by decide, by decide⟩
  | guide p s port =>
      cases port with
      | entrance =>
          refine ⟨"c43-r1-guide-in[", (paritySpell p ++ "," ++ sourceName s ++ "]"), ?_, by decide,
              (by change "c43-r1-guide-in[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨7, by decide, by decide, by decide⟩
      | edge i =>
          refine ⟨"c43-r1-edge[guide,", (paritySpell p ++ "," ++ sourceName s ++ "," ++
              toString i.val ++ "]"), ?_, by decide, (by change "c43-r1-edge[guide,".toList[0]? =
                                                          some 'c'; decide), ?_⟩
          · change ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
              toString i.val ++ "]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨7, by decide, by decide, by decide⟩
      | fork =>
          refine ⟨"c43-r1-guide-fork[", (paritySpell p ++ "," ++ sourceName s ++ "]"),
              ?_, by decide, (by change "c43-r1-guide-fork[".toList[0]? = some 'c'; decide), ?_⟩
          · change ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") = _
            simp only [String.append_assoc]
          · intro _
            exact ⟨7, by decide, by decide, by decide⟩
  | downDown a =>
      refine ⟨"z9-down[z9-down[", (labelSpell a ++ "]]"), ?_, by decide,
          (by change "z9-down[z9-down[".toList[0]? = some 'z'; decide), ?_⟩
      · change ("z9-down[z9-down[" ++ labelSpell a ++ "]]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨0, by decide, by decide, by decide⟩
  | entryRoute =>
      refine ⟨"c43-r1-Q6SER[entry-route]", (""), ?_, by decide,
          (by change "c43-r1-Q6SER[entry-route]".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER[entry-route]" ++ "") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | resetStart p key =>
      refine ⟨"c43-r1-reset-start[", (paritySpell p ++ "," ++ resetKeySpell key ++ "]"),
          ?_, by decide, (by change "c43-r1-reset-start[".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | doubleIn p s b =>
      refine ⟨"c43-r1-Q6SER-double-in[", (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]"), ?_, by decide, (by change "c43-r1-Q6SER-double-in[".toList[0]? =
                                                  some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | doubleOut p s b =>
      refine ⟨"c43-r1-Q6SER-double-out[", (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]"), ?_, by decide, (by change "c43-r1-Q6SER-double-out[".toList[0]? =
                                                  some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | doubleEdge p s b i =>
      refine ⟨"c43-r1-edge[Q6SER,double-store,", (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "," ++ toString i.val ++ "]"), ?_, by decide,
          (by change "c43-r1-edge[Q6SER,double-store,".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "," ++ toString i.val ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | markIn p s =>
      refine ⟨"c43-r1-Q6SEAL-mark[", (guidePortSpell p s .entrance ++ "]"), ?_, by decide,
          (by change "c43-r1-Q6SEAL-mark[".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | markEdge p s i =>
      refine ⟨"c43-r1-edge[Q6SEAL,mark,", (guidePortSpell p s .entrance ++ "," ++ toString i ++
          "]"), ?_, by decide, (by change "c43-r1-edge[Q6SEAL,mark,".toList[0]? = some 'c'; decide),
          ?_⟩
      · change ("c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++ "," ++ toString i ++
          "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | backwriteIn =>
      refine ⟨"c43-r1-Q6SER[backwrite,o,in]", (""), ?_, by decide,
          (by change "c43-r1-Q6SER[backwrite,o,in]".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER[backwrite,o,in]" ++ "") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | backwriteEdge i =>
      refine ⟨"c43-r1-edge[Q6SER,backwrite,o,", (toString i.val ++ "]"), ?_, by decide,
          (by change "c43-r1-edge[Q6SER,backwrite,o,".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩
  | backwriteResume =>
      refine ⟨"c43-r1-Q6SER[backwrite,o,resume]", (""), ?_, by decide,
          (by change "c43-r1-Q6SER[backwrite,o,resume]".toList[0]? = some 'c'; decide), ?_⟩
      · change ("c43-r1-Q6SER[backwrite,o,resume]" ++ "") = _
        simp only [String.append_assoc]
      · intro _
        exact ⟨7, by decide, by decide, by decide⟩

private theorem spelling_first (l : Label) :
    (labelSpell l).toList[0]? =
      (match l with | .downDown _ => some 'z' | _ => some 'c') := by
  obtain ⟨pre, tail, he, hlen, hchar, _⟩ := spelling_prefix l
  rw [he, prefix_char 0 pre tail hlen]
  exact hchar

private theorem ln_source_of_eq (s s' : State)
    (h : labelSpell (.north (.ln true s 0)) = labelSpell (.north (.ln true s' 0))) :
    sourceName s = sourceName s' := by
  rw [ln_true_render s 0, ln_true_render s' 0] at h
  exact (String.append_right_inj "c43-r1-north[north17[base,ln[o,o:k").mp
    ((String.append_left_inj ("," ++ toString (0 : Fin 2).val ++ "]]]")).mp h)

private theorem ln_one_ne_zero (s s' : State) :
    labelSpell (.north (.ln true s 1)) ≠ labelSpell (.north (.ln true s' 0)) := by
  intro h
  rw [ln_true_render s 1, ln_true_render s' 0] at h
  have hc := congrArg (fun text : String => text.toList.reverse[3]?) h
  rw [suffix_char 3 _ ("," ++ toString (1 : Fin 2).val ++ "]]]") (by decide),
    suffix_char 3 _ ("," ++ toString (0 : Fin 2).val ++ "]]]") (by decide)] at hc
  exact (by decide : ("," ++ toString (1 : Fin 2).val ++ "]]]").toList.reverse[3]? ≠
    ("," ++ toString (0 : Fin 2).val ++ "]]]").toList.reverse[3]?) hc

/-- A label with no typed LN namespace cannot spell an unwrapped LN port.
Only fixed namespace characters are inspected, independently of state names. -/
theorem noLN_base_ne (l : Label) (h : lnKey l = none)
    (p : Parity) (s : State) (i : Fin 2) :
    labelSpell l ≠ labelSpell (.north (.ln p s i)) := by
  obtain ⟨pre, tail, he, _, _, hsep⟩ := spelling_prefix l
  obtain ⟨k, hk, hk', hne⟩ := hsep h
  rw [he, ln_render]
  exact prefixes_ne k _ _ _ _ hk hk' hne

/-- The same namespace exclusion under the one source tail wrapper. -/
theorem noLN_wrapped_ne (l : Label) (h : lnKey l = none)
    (p : Parity) (s : State) (i : Fin 2) :
    labelSpell l ≠ labelSpell (.downDown (.north (.ln p s i))) := by
  intro he
  cases l with
  | downDown a => exact noLN_base_ne a h p s i (wrap_inj he)
  | _ =>
      have hc := congrArg (fun text : String => text.toList[0]?) he
      rw [spelling_first, spelling_first] at hc
      exact (by decide : (some 'c' : Option Char) ≠ some 'z') hc

/-- Targeted source localization before String decoding: a source tile
receiving the LN spelling must belong to the original reader piece. -/
theorem station_ln_spelling_reader (s s' : State) (b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ Tile.Construction.Prefix.Station.stationPiece true s' b')
    (hf : physicalSpell t xm = some (labelSpell (lnPort s))) :
    ∃ r : Role, (readerPos b' r, readerTile true s' b' r) = (q,t) := by
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    exact ⟨r,he⟩
  · have hn := hn xm
    cases he : t xm with
    | none => simp [physicalSpell, he] at hf
    | some l =>
      simp only [physicalSpell, he, Option.map_some, Option.some.injEq] at hf
      simp only [he, Option.bind_some] at hn
      unfold lnPort at hf
      split_ifs at hf
      · exact False.elim (noLN_wrapped_ne l hn true s 0 hf)
      · exact False.elim (noLN_base_ne l hn true s 0 hf)

private theorem pb_input_ne_ln (s s' : State) (b' : Bool) :
    physicalSpell (readerTile true s' b' .pb) xm ≠ some (labelSpell (lnPort s)) := by
  intro he
  cases ht : Tile.Construction.Prefix.Transition.hasTail s <;>
    cases ht' : Tile.Construction.Prefix.Transition.hasTail s' <;>
    simp [physicalSpell, readerTile, rawTile, lnPort, ht, ht', xm, xp, zm] at he
  all_goals first
    | exact ln_one_ne_zero s' s he
    | exact ln_one_ne_zero s' s (wrap_inj he)
    | (have hc := congrArg (fun text : String => text.toList[0]?) he
       rw [spelling_first, spelling_first] at hc
       first
       | exact (by decide : (some 'c' : Option Char) ≠ some 'z') hc
       | exact (by decide : (some 'z' : Option Char) ≠ some 'c') hc)

private theorem noLN_port_ne (g : Option Label) (hg : g.bind lnKey = none)
    (s : State) : g.map labelSpell ≠ some (labelSpell (lnPort s)) := by
  intro hf
  cases g with
  | none => simp at hf
  | some l =>
    simp only [Option.bind_some] at hg
    simp only [Option.map_some, Option.some.injEq] at hf
    unfold lnPort at hf
    split_ifs at hf
    · exact noLN_wrapped_ne l hg true s 0 hf
    · exact noLN_base_ne l hg true s 0 hf

private theorem reader_ln_spelling_role (s s' : State) (b' : Bool) (r : Role)
    (hf : physicalSpell (readerTile true s' b' r) xm = some (labelSpell (lnPort s))) :
    r = .ln := by
  cases r <;> first
    | rfl
    | exact False.elim (pb_input_ne_ln s s' b' hf)
    | exact False.elim (noLN_port_ne _ (by rw [reader_xm_key]) s hf)

private theorem ln_physical_of_input (s s' : State) (b b' : Bool)
    (hf : physicalSpell (readerTile true s' b' .ln) xm = some (labelSpell (lnPort s))) :
    physicalSpell (readerTile true s' b' .ln) = physicalSpell (readerTile true s b .ln) := by
  cases ht : Tile.Construction.Prefix.Transition.hasTail s <;>
    cases ht' : Tile.Construction.Prefix.Transition.hasTail s' <;>
    simp [physicalSpell, readerTile, rawTile, lnPort, ht, ht', xm, xp, zm] at hf
  all_goals first
    | (have hc := congrArg (fun text : String => text.toList[0]?) hf
       rw [spelling_first, spelling_first] at hc
       first
       | exact False.elim ((by decide : (some 'c' : Option Char) ≠ some 'z') hc)
       | exact False.elim ((by decide : (some 'z' : Option Char) ≠ some 'c') hc))
    | (have hs : sourceName s' = sourceName s := by
         first
         | exact ln_source_of_eq s' s hf
         | exact ln_source_of_eq s' s (wrap_inj hf)
       funext e
       by_cases hx : e = xm <;> by_cases hp : e = xp <;>
         simp_all [physicalSpell, readerTile, rawTile, ht, ht', wrap_eq,
           ln_true_render, hs, xm, xp, zm])

/-- The actual String receiver is determined without recovering the semantic
state from its spelling. The shared state-name substring fixes both LN faces. -/
theorem string_ln_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock)
    (hf : t xm = some (labelSpell (lnPort s))) :
    t = physicalSpell (readerTile true s b .ln) := by
  obtain ⟨s',b',q,a,hm,he⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp
      ht
  subst t
  obtain ⟨r,he⟩ := station_ln_spelling_reader s s' b' q a hm hf
  cases he
  have he := reader_ln_spelling_role s s' b' r hf
  subst r
  exact ln_physical_of_input s s' b b' hf

/-- Exact first reader receiver in the physical String image of the original
odd station family, without any injectivity assumption on label spelling. -/
theorem string_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stringFamily.fibre xm (some (labelSpell (lnPort s))) =
      {physicalSpell (readerTile true s b .ln)} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact string_ln_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .ln,readerTile true s b .ln,?_,rfl⟩
      simp [Tile.Construction.Prefix.Station.stationPiece,
          Tile.Construction.Prefix.Station.nativePiece, readerPiece]
    · unfold physicalSpell readerTile rawTile lnPort
      split_ifs <;> simp_all [xm, xp, zm]

private theorem namespace_ne_ln (l : String)
    (h0 : l.toList[0]? = some 'c') (h7 : l.toList[7]? ≠ some 'n') (s : State) :
    l ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have hc := congrArg (fun text : String => text.toList[0]?) he
    rw [h0, spelling_first] at hc
    exact (by decide : (some 'c' : Option Char) ≠ some 'z') hc
  · have hc := congrArg (fun text : String => text.toList[7]?) he
    rw [ln_render, prefix_char 7 "c43-r1-north[north17[base,ln[" _ (by decide)] at hc
    exact h7 hc

private theorem prefix_namespace_ne_ln (pre tail : String)
    (hlen : 7 < pre.toList.length)
    (h0 : pre.toList[0]? = some 'c') (h7 : pre.toList[7]? ≠ some 'n') (s : State) :
    pre ++ tail ≠ labelSpell (lnPort s) := by
  apply namespace_ne_ln
  · rw [prefix_char 0 pre tail (by omega)]
    exact h0
  · rw [prefix_char 7 pre tail hlen]
    exact h7

private theorem reset_namespace_ne_ln (l : String) (s : State) :
    Tile.Construction.Prefix.WorkingReset.namespaceReset l ≠ labelSpell (lnPort s) := by
  change ("c43-r1-Q6SER-working-reset[" ++ l ++ "]") ≠ labelSpell (lnPort s)
  rw [String.append_assoc]
  apply prefix_namespace_ne_ln <;> decide

private theorem reset_first_ne_ln (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.firstLabel p ≠ labelSpell (lnPort s) := by
  cases p <;> first
    | exact reset_namespace_ne_ln _ s
    | (apply namespace_ne_ln <;> simp [Tile.Construction.Prefix.WorkingReset.firstLabel,
        Tile.Construction.Prefix.WorkingReset.resetEntry, String.toList_append])

private theorem reset_final_ne_ln (p : Tile.Construction.Prefix.Stitch.ResetPhase) (s : State) :
    Tile.Construction.Prefix.WorkingReset.finalLabel p ≠ labelSpell (lnPort s) := by
  cases p <;> first
    | exact reset_namespace_ne_ln _ s
    | (apply namespace_ne_ln <;> simp [Tile.Construction.Prefix.WorkingReset.finalLabel,
        Tile.Construction.Prefix.WorkingReset.returnEntry, String.toList_append])

private theorem reset_role_no_ln (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (s : State) (e : Direction 3) :
    Tile.Construction.Prefix.WorkingReset.faces r e ≠ some (labelSpell (lnPort s)) := by
  intro h
  cases r with
  | inl pi =>
    obtain ⟨p,i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals first
      | exact reset_first_ne_ln _ s h
      | exact reset_final_ne_ln _ s h
      | exact reset_namespace_ne_ln _ s h
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals first
      | exact reset_first_ne_ln _ s h
      | exact reset_namespace_ne_ln _ s h

/-- Actual working-reset labels cannot receive the first reader LN port,
on any face, by their fixed source namespace prefixes. -/
theorem reset_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.WorkingReset.family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  obtain ⟨r,rfl,hf⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff _ _ _).mp
    (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hf⟩)
  exact reset_role_no_ln r s e hf

private theorem return_port_ne_ln (p : Tile.Construction.Prefix.Return.Port) (s : State) :
    Tile.Construction.Prefix.Return.spell p ≠ labelSpell (lnPort s) := by
  cases p with
  | entrance i =>
      change ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ "," ++ toString i ++ "]") ≠ _
      simp only [String.append_assoc]
      apply prefix_namespace_ne_ln <;> decide
  | middle i =>
      change ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ "," ++ toString i ++ "]") ≠ _
      simp only [String.append_assoc]
      apply prefix_namespace_ne_ln <;> decide
  | terminal i =>
      change ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ "," ++ toString i ++ "]") ≠ _
      simp only [String.append_assoc]
      apply prefix_namespace_ne_ln <;> decide
  | forkIn => apply namespace_ne_ln <;> decide
  | continuePort => apply namespace_ne_ln <;> decide
  | stopPort => apply namespace_ne_ln <;> decide
  | fromHead => apply namespace_ne_ln <;> decide
  | toQ0 => apply namespace_ne_ln <;> decide

/-- The actual periodic-return family has no LN receiver; the proof keeps
its semantic port constructors and does not enumerate path roles. -/
theorem return_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.Return.family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  intro hf
  change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨r,rfl⟩ := ht
  change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell =
    some (labelSpell (lnPort s)) at hf
  cases he : Tile.Construction.Prefix.Return.typedFaces r e with
  | none => simp [he] at hf
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at hf
    exact return_port_ne_ln p s hf

end Tile.Construction.Prefix.StringLN
#print axioms Tile.Construction.Prefix.StringLN.noLN_base_ne

#print axioms Tile.Construction.Prefix.StringLN.noLN_wrapped_ne

#print axioms Tile.Construction.Prefix.StringLN.station_ln_spelling_reader

#print axioms Tile.Construction.Prefix.StringLN.string_ln_receiver_unique

#print axioms Tile.Construction.Prefix.StringLN.string_ln_fibre

#print axioms Tile.Construction.Prefix.StringLN.reset_ln_no_receiver
#print axioms Tile.Construction.Prefix.StringLN.return_ln_no_receiver
