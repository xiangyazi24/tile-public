/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
All-private-Q exclusion for actual PROBE6 reader-label spellings.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No stock enumeration.
-/
module
public import Tile.Construction.Prefix.ProbeReader
public import Tile.Construction.Frames.Frozen

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader

/-- These four literal heads classify the actual three-constructor Label type. -/
inductive SpellingHead where
  | north | guide | reset | edge

def SpellingHead.text : SpellingHead → String
  | .north => "c43-r1-n"
  | .guide => "c43-r1-g"
  | .reset => "c43-r1-r"
  | .edge => "c43-r1-e"

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

/-- Both frames append only after the arbitrary source/query suffixes. -/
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

theorem spellingHead_separates (h : SpellingHead) :
    7 < h.text.toList.length ∧
      7 < ("c43-r1-Q" : String).toList.length ∧
      h.text.toList[7]? ≠ ("c43-r1-Q" : String).toList[7]? := by
  cases h <;> decide

#print axioms framed_prefix_ne
#print axioms spellingHead_separates

/-- Factor the shared northBase literal once, before any semantic case split. -/
theorem northBase_prefix (raw : String) :
    ∃ rest : String, northBase raw = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[base," ++ raw ++ "]]", ?_⟩
  change "c43-r1-north[north17[base," ++ raw ++ "]]" = _
  rw [show ("c43-r1-north[north17[base," : String) =
    "c43-r1-n" ++ "orth[north17[base," from rfl]
  simp only [String.append_assoc]

#print axioms northBase_prefix


end Tile.Construction.Probe.PrivateExclusion
