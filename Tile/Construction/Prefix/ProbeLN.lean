/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StringLN
public import Tile.Construction.Prefix.ProbeFamily

@[expose] public section


/-! PROBE6 contributes no receivers for the Q6SER first reader wire.
The proof classifies namespaces of arbitrary semantic labels, then uses the
actual ProbeFamily source map; it does not inspect generated stock rows. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeLN
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers


private theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

private theorem prefixes_ne (a b : String) {x y : String}
    (k : Nat) (ca cb : Char)
    (ha : a.toList[k]? = some ca)
    (hb : b.toList[k]? = some cb)
    (hne : ca ≠ cb) : a ++ x ≠ b ++ y := by
  intro h
  have hc := congrArg (fun z : String => z.toList[k]?) h
  have hka : k < a.toList.length := (List.getElem?_eq_some_iff.mp ha).1
  have hkb : k < b.toList.length := (List.getElem?_eq_some_iff.mp hb).1
  rw [prefix_char k a x hka, prefix_char k b y hkb, ha, hb] at hc
  exact hne (Option.some.inj hc)

private theorem append_assoc3 (a b c : String) :
    a ++ b ++ c = a ++ (b ++ (c)) := by
  simp only [String.append_assoc]

private theorem append_assoc4 (a b c d : String) :
    a ++ b ++ c ++ d = a ++ (b ++ (c ++ (d))) := by
  simp only [String.append_assoc]

private theorem append_assoc5 (a b c d e : String) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ (c ++ (d ++ (e)))) := by
  simp only [String.append_assoc]

private theorem append_assoc6 (a b c d e f : String) :
    a ++ b ++ c ++ d ++ e ++ f = a ++ (b ++ (c ++ (d ++ (e ++ (f))))) := by
  simp only [String.append_assoc]

private theorem append_assoc7 (a b c d e f g : String) :
    a ++ b ++ c ++ d ++ e ++ f ++ g = a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g)))))) := by
  simp only [String.append_assoc]

private theorem extend_literal_prefix (lit pre rest tail : String)
    (h : lit = pre ++ rest) : lit ++ tail = pre ++ (rest ++ tail) := by
  exact (congrArg (fun text : String => text ++ tail) h).trans
    (append_assoc3 pre rest tail)

private theorem q6_name_factor (s : State) :
    ∃ tail : String, sourceName s = "Q" ++ tail := by
  cases s with
  | head =>
    refine ⟨"6SER.HEAD", ?_⟩
    change "Q6SER.HEAD" = "Q" ++ "6SER.HEAD"
    decide
  | bad =>
    refine ⟨"6SER.BAD", ?_⟩
    change "Q6SER.BAD" = "Q" ++ "6SER.BAD"
    decide
  | done =>
    refine ⟨"6SER.DONE.15.0.p", ?_⟩
    change "Q6SER.DONE.15.0.p" = "Q" ++ "6SER.DONE.15.0.p"
    decide
  | d0 q =>
    refine ⟨"6SER.D0.0.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.D0.0.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.D0.0.0.p" "Q" "6SER.D0.0.0.p" (bitsCode q.1) (by decide)
  | d1 q =>
    refine ⟨"6SER.D1.0.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.D1.0.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.D1.0.0.p" "Q" "6SER.D1.0.0.p" (bitsCode q.1) (by decide)
  | mark q =>
    refine ⟨"6SER.MARK.0.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.MARK.0.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.MARK.0.0.p" "Q" "6SER.MARK.0.0.p" (bitsCode q.1) (by decide)
  | a i saved q =>
    refine ⟨"6SER.A." ++ (toString (i.val + 1) ++ ("." ++
        ((if saved then "1" else "0") ++ (".p" ++ (bitsCode q.1))))), ?_⟩
    change ("Q6SER.A." ++ toString (i.val + 1) ++ "." ++ (if saved then "1" else "0") ++ ".p" ++
        bitsCode q.1) = _
    exact (append_assoc6 ("Q6SER.A.") (toString (i.val + 1)) (".") ((if saved then "1" else "0"))
        (".p") (bitsCode q.1)).trans
      (extend_literal_prefix "Q6SER.A." "Q" "6SER.A." (toString (i.val + 1) ++
          ("." ++ ((if saved then "1" else "0") ++ (".p" ++ (bitsCode q.1))))) (by decide))
  | b i q =>
    refine ⟨"6SER.B." ++ (toString (i.val + 1) ++ (".0.p" ++ (bitsCode q.1))), ?_⟩
    change ("Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode q.1) = _
    exact (append_assoc4 ("Q6SER.B.") (toString (i.val + 1)) (".0.p") (bitsCode q.1)).trans
      (extend_literal_prefix "Q6SER.B." "Q" "6SER.B." (toString (i.val + 1) ++
          (".0.p" ++ (bitsCode q.1))) (by decide))
  | body q =>
    refine ⟨"6SER.BODY.15.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.BODY.15.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.BODY.15.0.p" "Q" "6SER.BODY.15.0.p" (bitsCode q.1)
        (by decide)
  | probe q =>
    refine ⟨"6SER.P.15.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.P.15.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.P.15.0.p" "Q" "6SER.P.15.0.p" (bitsCode q.1) (by decide)
  | ending q =>
    refine ⟨"6SER.E.15.0.p" ++ (bitsCode q.1), ?_⟩
    change ("Q6SER.E.15.0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "Q6SER.E.15.0.p" "Q" "6SER.E.15.0.p" (bitsCode q.1) (by decide)

private theorem probe_name_factor (s : Tile.Construction.Prefix.ProbeState.State) :
    ∃ tail : String, Tile.Construction.Prefix.ProbeState.sourceName s = "P" ++ tail := by
  cases s with
  | head =>
    refine ⟨"ROBE6.HEAD", ?_⟩
    change "PROBE6.HEAD" = "P" ++ "ROBE6.HEAD"
    decide
  | bad =>
    refine ⟨"ROBE6.BAD", ?_⟩
    change "PROBE6.BAD" = "P" ++ "ROBE6.BAD"
    decide
  | start q =>
    refine ⟨"ROBE6.S.b1.seen0.p" ++ (bitsCode q.1), ?_⟩
    change ("PROBE6.S.b1.seen0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "PROBE6.S.b1.seen0.p" "P" "ROBE6.S.b1.seen0.p" (bitsCode q.1)
        (by decide)
  | digits0 q =>
    refine ⟨"ROBE6.P.b1.seen0.p" ++ (bitsCode q.1), ?_⟩
    change ("PROBE6.P.b1.seen0.p" ++ bitsCode q.1) = _
    exact extend_literal_prefix "PROBE6.P.b1.seen0.p" "P" "ROBE6.P.b1.seen0.p" (bitsCode q.1)
        (by decide)
  | digits1 borrow q =>
    refine ⟨"ROBE6.P.b" ++ (Tile.Construction.Prefix.ProbeState.boolCode borrow ++
        (".seen1.p" ++ (bitsCode q.1))), ?_⟩
    change ("PROBE6.P.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p" ++
        bitsCode q.1) = _
    exact (append_assoc4 ("PROBE6.P.b") (Tile.Construction.Prefix.ProbeState.boolCode borrow)
        (".seen1.p") (bitsCode q.1)).trans
      (extend_literal_prefix "PROBE6.P.b" "P" "ROBE6.P.b"
          (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p" ++ (bitsCode q.1)))
          (by decide))
  | ending borrow q =>
    refine ⟨"ROBE6.E.b" ++ (Tile.Construction.Prefix.ProbeState.boolCode borrow ++
        (".seen1.p" ++ (bitsCode q.1))), ?_⟩
    change ("PROBE6.E.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p" ++
        bitsCode q.1) = _
    exact (append_assoc4 ("PROBE6.E.b") (Tile.Construction.Prefix.ProbeState.boolCode borrow)
        (".seen1.p") (bitsCode q.1)).trans
      (extend_literal_prefix "PROBE6.E.b" "P" "ROBE6.E.b"
          (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p" ++ (bitsCode q.1)))
          (by decide))
  | done borrow =>
    refine ⟨"ROBE6.DONE.b" ++ (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p")),
        ?_⟩
    change ("PROBE6.DONE.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p") =
        _
    exact (append_assoc3 ("PROBE6.DONE.b") (Tile.Construction.Prefix.ProbeState.boolCode borrow)
        (".seen1.p")).trans
      (extend_literal_prefix "PROBE6.DONE.b" "P" "ROBE6.DONE.b"
          (Tile.Construction.Prefix.ProbeState.boolCode borrow ++ (".seen1.p")) (by decide))

private theorem q6_name_char (s : State) :
    (sourceName s).toList[0]? = some 'Q' := by
  obtain ⟨tail, h⟩ := q6_name_factor s
  rw [h, prefix_char 0 "Q" tail (by decide)]
  decide

private theorem probe_name_char (s : Tile.Construction.Prefix.ProbeState.State) :
    (Tile.Construction.Prefix.ProbeState.sourceName s).toList[0]? = some 'P' := by
  obtain ⟨tail, h⟩ := probe_name_factor s
  rw [h, prefix_char 0 "P" tail (by decide)]
  decide

private theorem northBase_payload_eq (a b : String)
    (h : Tile.Construction.Prefix.ProbeReader.northBase a = northBase b) : a = b := by
  change (("c43-r1-north[north17[base," ++ a) ++ "]]") =
    (("c43-r1-north[north17[base," ++ b) ++ "]]") at h
  exact (String.append_right_inj "c43-r1-north[north17[base,").mp
    ((String.append_left_inj "]]").mp h)

private theorem q6_northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? = some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

private theorem q6_ln_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  change (northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
    toString (0 : Fin 2).val ++ "]")).toList[7]? = some 'n'
  exact q6_northBase_char7 _

private theorem q6_down_first (l : Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by decide)]
  decide

private theorem probe_guide_render (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (port : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    ∃ pre tail : String, Tile.Construction.Prefix.ProbeReader.guidePortSpell p s port = pre ++
        tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧
      pre.toList[7]? ≠ some 'n' := by
  cases port with
  | entrance =>
    refine ⟨"c43-r1-guide-in[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeState.sourceName s ++ ("]")))),
        ?_, by decide, by decide, by decide⟩
    change ("c43-r1-guide-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeState.sourceName s ++ "]") = _
    exact append_assoc5 ("c43-r1-guide-in[") (Tile.Construction.Prefix.ProbeReader.paritySpell p)
        (",") (Tile.Construction.Prefix.ProbeState.sourceName s) ("]")
  | edge i =>
    refine ⟨"c43-r1-edge[guide,", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeState.sourceName s ++
        ("," ++ (toString i.val ++ ("]")))))), ?_, by decide, by decide, by decide⟩
    change ("c43-r1-edge[guide," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeState.sourceName s ++ "," ++ toString i.val ++ "]") = _
    exact append_assoc7 ("c43-r1-edge[guide,") (Tile.Construction.Prefix.ProbeReader.paritySpell p)
        (",") (Tile.Construction.Prefix.ProbeState.sourceName s) (",") (toString i.val) ("]")
  | fork =>
    refine ⟨"c43-r1-guide-fork[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeState.sourceName s ++ ("]")))),
        ?_, by decide, by decide, by decide⟩
    change ("c43-r1-guide-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeState.sourceName s ++ "]") = _
    exact append_assoc5 ("c43-r1-guide-fork[") (Tile.Construction.Prefix.ProbeReader.paritySpell p)
        (",") (Tile.Construction.Prefix.ProbeState.sourceName s) ("]")

private theorem probe_reset_render (p : Bool) (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.resetStart p k) = "c43-r1-reset-start[" ++
      (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ("," ++ (Tile.Construction.Prefix.ProbeReader.resetKeySpell k ++ "]"))) := by
  change ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
    Tile.Construction.Prefix.ProbeReader.resetKeySpell k ++ "]") = _
  exact append_assoc5 _ _ _ _ _

private theorem closing_brackets : "]" ++ "]]" = "]]]" := by decide

private theorem q6_ln_render (s : State) :
    labelSpell (.north (.ln true s 0)) =
      "c43-r1-north[north17[base,ln[" ++
        (paritySpell true ++ "," ++ stateSpell true s ++ "," ++
          toString (0 : Fin 2).val ++ "]]]") := by
  change ("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]" = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from by decide]
  simp only [String.append_assoc, closing_brackets]

private theorem probe_bridge_render (tr : Tile.Construction.Prefix.ProbeReader.Transition)
    (number : Fin 2) (outgoing : Bool) :
    Tile.Construction.Prefix.ProbeReader.northPortSpell (.bridge tr number outgoing) =
      "c43-r1-north[north17[bridge," ++
        (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ ("," ++ (toString number.val ++
          ("," ++ ((if outgoing then "out" else "in") ++ "]]"))))) := by
  change ("c43-r1-north[north17[bridge," ++
    Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++ toString number.val ++ "," ++
      (if outgoing then "out" else "in") ++ "]]") = _
  exact append_assoc7 _ _ _ _ _ _ _

private theorem q6_ln_base_render (s : State) :
    labelSpell (.north (.ln true s 0)) =
      northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
        toString (0 : Fin 2).val ++ "]") := rfl

private theorem ln_payload_render (p name index : String) :
    "ln[" ++ p ++ "," ++ (p ++ ":k" ++ name) ++ "," ++ index ++ "]" =
      ("ln[" ++ p ++ "," ++ p ++ ":k") ++ (name ++ ("," ++ index ++ "]")) := by
  simp only [String.append_assoc]

private theorem probe_northBase_factor (raw : String) :
    Tile.Construction.Prefix.ProbeReader.northBase raw = "c" ++
      ("43-r1-north[north17[base," ++ (raw ++ "]]")) := by
  change ("c43-r1-north[north17[base," ++ raw) ++ "]]" = _
  exact (append_assoc3 _ _ _).trans
    (extend_literal_prefix "c43-r1-north[north17[base," "c"
      "43-r1-north[north17[base," (raw ++ "]]") (by decide))

/-- Constructor elimination exposes String equalities; character observations
only concern the fresh literal prefix witnesses, never the semantic spelling. -/
private theorem probe_north_grammar (n : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    (∃ (p : Bool) (q : Tile.Construction.Prefix.ProbeState.State) (i : Fin 2),
      Tile.Construction.Prefix.ProbeReader.northPortSpell n =
          Tile.Construction.Prefix.ProbeReader.northBase ("ln[" ++
          Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
          Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++ toString i.val ++ "]")) ∨
    (∃ pre tail : String,
      Tile.Construction.Prefix.ProbeReader.northPortSpell n =
          Tile.Construction.Prefix.ProbeReader.northBase (pre ++ tail) ∧
      ∃ (k : Nat) (a b : Char), pre.toList[k]? = some a ∧
        "ln[".toList[k]? = some b ∧ a ≠ b) ∨
    (∃ tail : String,
      Tile.Construction.Prefix.ProbeReader.northPortSpell n = "c43-r1-north[north17[bridge," ++
          tail) := by
  cases n with
  | lo p q number =>
    apply Or.inr
    apply Or.inl
    refine ⟨"lo[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (toString number ++ ("]")))))), ?_, 1, 'o', 'n', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("lo[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++ toString number ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("lo[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",") (toString number) ("]"))
  | ln p q i =>
    exact Or.inl ⟨p, q, i, rfl⟩
  | bi p q =>
    apply Or.inr
    apply Or.inl
    refine ⟨"bi[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ ("]")))), ?_, 0, 'b',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("bi[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("bi[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) ("]"))
  | cp p q =>
    apply Or.inr
    apply Or.inl
    refine ⟨"cp[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ ("]")))), ?_, 0, 'c',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("cp[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("cp[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) ("]"))
  | branch p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"branch[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 'b',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("branch[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("branch[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | q p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"q[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 'q',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("q[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("q[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | d p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"d[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 'd',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("d[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("d[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | sa p q b =>
    apply Or.inr
    apply Or.inl
    refine ⟨"sa[", (Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.stateSpell p q ++
        ("," ++ (Tile.Construction.Prefix.ProbeReader.bitSpell b ++ ("]")))))), ?_, 0, 's',
        'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("sa[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++
        Tile.Construction.Prefix.ProbeReader.bitSpell b ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc7 ("sa[") (Tile.Construction.Prefix.ProbeReader.paritySpell p) (",")
        (Tile.Construction.Prefix.ProbeReader.stateSpell p q) (",")
        (Tile.Construction.Prefix.ProbeReader.bitSpell b) ("]"))
  | store tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"store[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ ((match edge with | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc") ++
        ("]")))), ?_, 0, 's', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("store[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        (match edge with | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc") ++ "]") =
        Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("store[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        ((match edge with | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc")) ("]"))
  | northPath tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"np[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge ++ ("]")))), ?_, 0, 'n', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("np[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++ toString edge ++
        "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("np[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        (toString edge) ("]"))
  | evenJog tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"even-jog[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge.val ++ ("]")))), ?_, 0, 'e', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("even-jog[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge.val ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("even-jog[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        (toString edge.val) ("]"))
  | evenDrop tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"even-drop[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge.val ++ ("]")))), ?_, 0, 'e', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("even-drop[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge.val ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("even-drop[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr)
        (",") (toString edge.val) ("]"))
  | oddRepair tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"odd-repair[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge ++ ("]")))), ?_, 0, 'o', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("odd-repair[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("odd-repair[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr)
        (",") (toString edge) ("]"))
  | returnPath tr edge =>
    apply Or.inr
    apply Or.inl
    refine ⟨"return[", (Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++
        ("," ++ (toString edge ++ ("]")))), ?_, 0, 'r', 'l', by decide, by decide, by decide⟩
    change Tile.Construction.Prefix.ProbeReader.northBase
        ("return[" ++ Tile.Construction.Prefix.ProbeReader.transitionSpell tr ++ "," ++
        toString edge ++ "]") = Tile.Construction.Prefix.ProbeReader.northBase _
    exact congrArg Tile.Construction.Prefix.ProbeReader.northBase
        (append_assoc5 ("return[") (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) (",")
        (toString edge) ("]"))
  | bridge tr number outgoing =>
    exact Or.inr (Or.inr ⟨_, probe_bridge_render tr number outgoing⟩)

private theorem probe_north_factor (n : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    ∃ tail : String, Tile.Construction.Prefix.ProbeReader.northPortSpell n = "c" ++ tail := by
  rcases probe_north_grammar n with ⟨p, q, i, h⟩ | ⟨pre, tail, h, _⟩ | ⟨tail, h⟩
  · exact ⟨_, h.trans (probe_northBase_factor _)⟩
  · exact ⟨_, h.trans (probe_northBase_factor _)⟩
  · exact ⟨_, h.trans (extend_literal_prefix "c43-r1-north[north17[bridge," "c"
      "43-r1-north[north17[bridge," tail (by decide))⟩

private theorem probe_label_grammar (l : Tile.Construction.Prefix.ProbeReader.Label) :
    (∃ n : Tile.Construction.Prefix.ProbeReader.NorthPort,
        Tile.Construction.Prefix.ProbeReader.labelSpell l =
        Tile.Construction.Prefix.ProbeReader.northPortSpell n) ∨
    (∃ pre tail : String, Tile.Construction.Prefix.ProbeReader.labelSpell l = pre ++ tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧
      pre.toList[7]? ≠ some 'n') := by
  cases l with
  | north n => exact Or.inl ⟨n, rfl⟩
  | guide p q port =>
    apply Or.inr
    change ∃ pre tail : String, Tile.Construction.Prefix.ProbeReader.guidePortSpell p q port =
        pre ++ tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧ pre.toList[7]? ≠ some 'n'
    exact probe_guide_render p q port
  | resetStart p k =>
    exact Or.inr ⟨_, _, probe_reset_render p k, by decide, by decide, by decide⟩

private theorem probe_label_prefix (l : Tile.Construction.Prefix.ProbeReader.Label) :
    (Tile.Construction.Prefix.ProbeReader.labelSpell l).toList[0]? = some 'c' := by
  rcases probe_label_grammar l with ⟨n, h⟩ | ⟨pre, tail, h, hlen, hc, _⟩
  · obtain ⟨tail, hn⟩ := probe_north_factor n
    rw [h, hn, prefix_char 0 "c" tail (by decide)]
    decide
  · rw [h, prefix_char 0 pre tail (by omega)]
    exact hc

private theorem probe_ln_raw_ne (p : Bool) (q : Tile.Construction.Prefix.ProbeState.State)
    (i : Fin 2) (s : State) :
    Tile.Construction.Prefix.ProbeReader.northBase ("ln[" ++
        Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell p q ++ "," ++ toString i.val ++ "]") ≠
        northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
        toString (0 : Fin 2).val ++ "]") := by
  cases p with
  | false =>
    intro h
    have hr := northBase_payload_eq _ _ h
    change ("ln[" ++ "e" ++ "," ++ ("e" ++ ":k" ++ Tile.Construction.Prefix.ProbeState.sourceName
        q) ++ "," ++ toString i.val ++ "]") = ("ln[" ++ "o" ++ "," ++
        ("o" ++ ":k" ++ sourceName s) ++ "," ++ toString (0 : Fin 2).val ++ "]") at hr
    have hleft := ln_payload_render "e" (Tile.Construction.Prefix.ProbeState.sourceName q)
        (toString i.val)
    have hright := ln_payload_render "o" (sourceName s) (toString (0 : Fin 2).val)
    have hh := hleft.symm.trans (hr.trans hright)
    change "ln[e,e:k" ++ (Tile.Construction.Prefix.ProbeState.sourceName q ++
        ("," ++ toString i.val ++ "]")) =
      "ln[o,o:k" ++ (sourceName s ++ ("," ++ toString (0 : Fin 2).val ++ "]")) at hh
    exact (prefixes_ne "ln[e,e:k" "ln[o,o:k" 3 'e' 'o'
      (by decide) (by decide) (by decide)) hh
  | true =>
    intro h
    have hr := northBase_payload_eq _ _ h
    change ("ln[" ++ "o" ++ "," ++ ("o" ++ ":k" ++ Tile.Construction.Prefix.ProbeState.sourceName
        q) ++ "," ++ toString i.val ++ "]") = ("ln[" ++ "o" ++ "," ++
        ("o" ++ ":k" ++ sourceName s) ++ "," ++ toString (0 : Fin 2).val ++ "]") at hr
    have hleft := ln_payload_render "o" (Tile.Construction.Prefix.ProbeState.sourceName q)
        (toString i.val)
    have hright := ln_payload_render "o" (sourceName s) (toString (0 : Fin 2).val)
    have hh := hleft.symm.trans (hr.trans hright)
    change "ln[o,o:k" ++ (Tile.Construction.Prefix.ProbeState.sourceName q ++
        ("," ++ toString i.val ++ "]")) =
      "ln[o,o:k" ++ (sourceName s ++ ("," ++ toString (0 : Fin 2).val ++ "]")) at hh
    have hs := (String.append_right_inj "ln[o,o:k").mp hh
    exact (prefixes_ne (Tile.Construction.Prefix.ProbeState.sourceName q) (sourceName s) 0 'P' 'Q'
      (probe_name_char q) (q6_name_char s) (by decide)) hs

private theorem probe_north_ne_ln (n : Tile.Construction.Prefix.ProbeReader.NorthPort) (s : State) :
    Tile.Construction.Prefix.ProbeReader.northPortSpell n ≠ labelSpell (.north (.ln true s 0)) := by
  rcases probe_north_grammar n with ⟨p, q, i, h⟩ | ⟨pre, tail, h, k, a, b, ha, hb, hab⟩ | ⟨tail, h⟩
  · intro he
    exact probe_ln_raw_ne p q i s (h.symm.trans (he.trans (q6_ln_base_render s)))
  · intro he
    have hr := northBase_payload_eq _ _ (h.symm.trans (he.trans (q6_ln_base_render s)))
    have hh := hr.trans (append_assoc7 ("ln[") (paritySpell true) (",") (stateSpell true s) (",")
        (toString (0 : Fin 2).val) ("]"))
    exact (prefixes_ne pre "ln[" k a b ha hb hab) hh
  · intro he
    have hh := h.symm.trans (he.trans (q6_ln_render s))
    exact (prefixes_ne "c43-r1-north[north17[bridge," "c43-r1-north[north17[base,ln["
      22 'r' 'a' (by decide) (by decide) (by decide)) hh

/-- Every PROBE6 semantic label is distinct from the Q6SER LN0 spelling.
The sole matching outer namespace is north-LN, where the source grammar's
PROBE6/Q6SER initial distinguishes the states without enumerating them. -/
theorem probe_label_ne_ln (l : Tile.Construction.Prefix.ProbeReader.Label) (s : State) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠ labelSpell (lnPort s) := by
  intro he
  unfold lnPort at he
  split_ifs at he
  · have hc := congrArg (fun a : String => a.toList[0]?) he
    rw [probe_label_prefix, q6_down_first] at hc
    cases hc
  · rcases probe_label_grammar l with ⟨n, h⟩ | ⟨pre, tail, h, hlen, _, hne⟩
    · exact probe_north_ne_ln n s (h.symm.trans he)
    · have hc := congrArg (fun a : String => a.toList[7]?) (h.symm.trans he)
      rw [prefix_char 7 pre tail hlen, q6_ln_char7] at hc
      exact hne hc


/-- The entire original PROBE6 station source family excludes the Q6SER LN
receiving port on every face, via its actual physical spelling map. -/
theorem probe_ln_fibre_empty (s : State) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeFamily.stringFamily.fibre e
        (some (labelSpell (lnPort s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨p,s',b,q,a,hm,he,hf⟩ :=
    (Tile.Construction.Prefix.ProbeFamily.mem_stringFamily_fibre_iff _ _ _).mp ht
  unfold Tile.Construction.Prefix.ProbeReader.physicalSpell at hf
  cases ha : a e with
  | none => simp [ha] at hf
  | some l =>
    simp only [ha, Option.map_some, Option.some.injEq] at hf
    exact probe_label_ne_ln l s hf

end Tile.Construction.Prefix.ProbeLN
#print axioms Tile.Construction.Prefix.ProbeLN.probe_label_ne_ln
#print axioms Tile.Construction.Prefix.ProbeLN.probe_ln_fibre_empty
