/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenStationHeads
import Tile.Construction.Seed.ForeignLabelCensusHard
import Tile.Construction.Passes.Lift.SpellChars
import Lean.Elab.Tactic

/-!
# F against the even station heads: the stem predicate and its leaf tactic

`Stem ℓ`: the character list of `ℓ` begins with a literal `pc` that is prefix-incomparable with
every station head (`SepC pc`, decided on character lists against `headsC`, the character form
of `Tile.Construction.Prefix.EvenStationHeads.heads`, `heads_eq`).  Such a label is outside the
station namespace (`Stem.not_evenNs`), and stems survive appending on the right (`Stem.append`).

`qe_stem_lit` closes `Stem "literal"`: it computes (in the elaborator, on the two literals only)
the shortest prefix of the literal separated from the heads, and emits the decided separation
of that prefix (shared through an auxiliary lemma when the same prefix recurs).  The structural
walks of the F components (`Tile.Construction.Prefix.EvenFTrvDelay`, `…Lft`, `…Tdm`, `…Tdn`) are the
earlier draft's walks `R5StarHeadEvenF*` with this leaf; no family, inventory, state table or tile
catalogue is inspected by the tactic.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore (HeadIn)
open Tile.Construction.Prefix.EvenStationHeads (heads EvenNs)
open Tile.Construction.Passes.Lift.SpellChars

/-- The station heads as explicit character lists: the list generated from the even spelling
grammar, `Tile.Construction.Prefix.EvenStationHeads.headsChars`. -/
def headsC : List (List Char) := Tile.Construction.Prefix.EvenStationHeads.headsChars

/-- The character table is the station head list. -/
theorem heads_eq : heads = headsC.map String.ofList :=
    Tile.Construction.Prefix.EvenStationHeads.heads_chars

/-- A character prefix incomparable with every station head. -/
def SepC (pc : List Char) : Prop := ∀ q ∈ headsC, ¬ pc <+: q ∧ ¬ q <+: pc

instance sepCDecidable (pc : List Char) : Decidable (SepC pc) := by
  unfold SepC; infer_instance

/-- `s` begins with a literal separated from every station head. -/
def Stem (s : String) : Prop := ∃ pc : List Char, SepC pc ∧ pc <+: s.toList

abbrev Pre := Stem

theorem Stem.lit {s : String} (h : Pre s) : Stem s := h

theorem Stem.pre {s : String} (h : Stem s) : Pre s := h

/-- An arbitrary right continuation (frame, side or mode suffix) preserves a stem. -/
theorem Stem.append {s : String} (h : Stem s) (tail : String) : Stem (s ++ tail) := by
  obtain ⟨pc, hp, hl⟩ := h
  refine ⟨pc, hp, hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- **A stemmed label is outside the even station namespace.** -/
theorem Stem.not_evenNs {s : String} (h : Stem s) : ¬ EvenNs s := by
  rintro ⟨hd, hmem, hpre⟩
  obtain ⟨pc, hsep, hpc⟩ := h
  rw [heads_eq] at hmem
  obtain ⟨hc, hhc, rfl⟩ := List.mem_map.mp hmem
  rw [String.toList_ofList] at hpre
  obtain ⟨h1, h2⟩ := hsep hc hhc
  rcases List.prefix_or_prefix_of_prefix hpc hpre with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- A literal whose character list begins with a separated prefix. -/
theorem stem_of_lit (s : String) (pc rc : List Char) (hs : s = String.ofList (pc ++ rc))
    (h : SepC pc) : Stem s :=
  ⟨pc, h, by rw [hs, String.toList_ofList]; exact List.prefix_append _ _⟩

/-- Rendering the normalized tagged alphabet only appends a suffix. -/
theorem render_stem {g : Tile.Construction.Family.F0TaggedCore.FGlue} (h : Stem g.1) :
    Stem (Tile.Construction.Family.F0TaggedCore.render g) := by
  unfold Tile.Construction.Family.F0TaggedCore.render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- The shortest prefix length of `s` separated from the station heads (elaborator only; the
kernel re-checks the emitted separation against `headsC`). -/
def sepLen? (s : String) : Option Nat :=
  let cs := s.toList
  let hs := heads.map String.toList
  (List.range (cs.length + 1)).find? fun k =>
    let pc := cs.take k
    0 < k && hs.all fun q => !(pc.isPrefixOf q) && !(q.isPrefixOf pc)

open Lean Elab Tactic Meta in
/-- Close `Stem "literal"` (or `Pre "literal"`) by the shortest separated prefix. -/
elab "qe_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let arg := t.appArg!
  let .lit (.strVal s) := arg |
    throwError "qe_stem_lit: expected a literal spelling, got {arg}"
  let some k := sepLen? s |
    throwError "qe_stem_lit: no prefix of {repr s} separates from the station heads"
  let pc := s.toList.take k
  let rc := s.toList.drop k
  let pcE := toExpr pc
  let rcE := toExpr rc
  let prop := mkApp (mkConst ``SepC) pcE
  let inst := mkApp (mkConst ``sepCDecidable) pcE
  let val := mkApp3 (mkConst ``of_decide_eq_true) prop inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let lem ← mkAuxLemma [] prop val
  let hs ← mkEqRefl arg
  g.assign (mkApp5 (mkConst ``stem_of_lit) arg pcE rcE hs (mkConst lem))

macro "qe_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); qe_stem_lit))

macro "qe_np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by qe_stem_lit) | apply Stem.append))

macro "qe_fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); qe_np_stem_tac))

theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc,
    String.append_assoc, String.append_assoc]⟩

/-- Smoke tests of the leaf tactic on two F stems. -/
example : Stem "c43-r1-north[north17[base,lo[e,e:kTRV.H" := by qe_stem_lit
example : Stem ("c43-r1-guide-in[o," ++ "x") := by qe_fold_stem

end Tile.Construction.Prefix.Q6EvenFExclusion

#print axioms Tile.Construction.Prefix.Q6EvenFExclusion.heads_eq
#print axioms Tile.Construction.Prefix.Q6EvenFExclusion.Stem.not_evenNs
#print axioms Tile.Construction.Prefix.Q6EvenFExclusion.render_stem
