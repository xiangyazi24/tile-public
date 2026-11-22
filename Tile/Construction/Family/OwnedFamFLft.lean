/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamFTrv

/-!
# Family `f` against the odd Q6SER heads: the LFT component

Every face label of the R5 LFT String family (`lftFamily`: the sheared LIFT_1 stations and
keyed routes, and the LFT.2/3 copy passes) is `Tile.Construction.Family.OwnedFamF.Stem`.

The tile and list layers are those of `Tile.Construction.Family.AlphabetPresenter.NP.FLCLft`.  The
label layer is finer.  A LIFT_1 label is `LStem`:

* it begins with a literal `p` that has a separated stem and inside which neither renaming
  pattern of the copy passes (`LFT1.END.LFT1D`, `LFT1D`) can start (`LftGood`), or
* it is `h ++ "LFT1.END.LFT1D" ++ rest` or `h ++ "LFT1D" ++ rest` for an odd head `h`
  (`LHead`: `h ++ "L"` has a separated stem, and no pattern starts inside `h`).

At parity `o` every station, guide and reset label is `h ++ <state name> ++ rest` with a literal
head `h`, and the five shapes of a LIFT_1 state name (`LFT1.q…`, `LFT1.H`, `LFT1.END.LFT1D`,
`LFT1.END.LFT1T`, `LFT1.END.dormant-bad`) fall in one of the three alternatives
(`lft_state_lstem`).  The copy renaming keeps the head `h` and writes `LFT.<n>` / `LFT<n>` after
it (`replace_keep`, `replace_hit`), so the copied label still begins with `h ++ "L"`.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear

/-! ## Patterns that cannot start inside a literal -/

theorem ba_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]? = a[i]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos a i h, ByteArray.getElem_append_left h]

theorem ba_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b)[i]? = b[i - a.size]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h'' : i - a.size < b.size := by omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos b (i - a.size) h'',
    ByteArray.getElem_append_right h]

/-- A pattern that can start neither inside `h` nor inside `x` cannot start inside `h ++ x`
(each start position already disagrees inside its own piece). -/
theorem noStartIn_append {h x pat : String} (hh : NoStartIn h pat) (hx : NoStartIn x pat) :
    NoStartIn (h ++ x) pat := by
  intro q hq
  rw [String.toByteArray_append, ByteArray.size_append] at hq
  rw [String.toByteArray_append, ByteArray.size_append]
  by_cases hlt : q < h.toByteArray.size
  · obtain ⟨k, hk, hqk, hne⟩ := hh q hlt
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_left _ _ _ hqk]
    exact hne
  · obtain ⟨k, hk, hqk, hne⟩ := hx (q - h.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_right _ _ _ (by omega) (by omega)]
    have e : q + k - h.toByteArray.size = q - h.toByteArray.size + k := by omega
    rw [e]
    exact hne

theorem Pre.append {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

/-! ## Rename-stable stems -/

/-- A literal with a separated stem in which no LFT1 renaming pattern can start. -/
abbrev LftGood (p : String) : Prop :=
  Pre p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

/-- An odd head: `h ++ "L"` has a separated stem and no renaming pattern starts inside `h`. -/
abbrev LHead (h : String) : Prop :=
  Pre (h ++ "L") ∧ NoStartIn h "LFT1.END.LFT1D" ∧ NoStartIn h "LFT1D"

/-- `ℓ` begins with a rename-stable stemmed literal, or it is an odd head followed by one of
the two names the pass renaming rewrites in place. -/
def LStem (ℓ : String) : Prop :=
  (∃ p rest, LftGood p ∧ ℓ = p ++ rest) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1.END.LFT1D" ++ rest)) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1D" ++ rest))

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr (Or.inl ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)
  · exact Or.inr (Or.inr ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)

/-- A head followed by a name that begins with `L` is stemmed. -/
theorem stem_L {h : String} (hp : Pre (h ++ "L")) (x rest : String) :
    Stem (h ++ ("L" ++ x ++ rest)) := by
  have := (Stem.lit hp).append (x ++ rest)
  simpa only [String.append_assoc] using this

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact (Stem.lit hp.1).append rest
  · have e : ("LFT1.END.LFT1D" : String) = "L" ++ "FT1.END.LFT1D" := by decide
    rw [e]
    exact stem_L hh.1 _ _
  · have e : ("LFT1D" : String) = "L" ++ "FT1D" := by decide
    rw [e]
    exact stem_L hh.1 _ _

open Lean Elab Tactic in
/-- Succeeds exactly when the main goal is a predicate applied to a string literal. -/
elab "lit_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isApp do throwError "lit_goal: not an application"
  match t.appArg! with
  | .lit (.strVal _) => pure ()
  | _ => throwError "lit_goal: the argument is not a string literal"

/-- `LHead` of a literal head. -/
macro "lhead_tac" : tactic =>
  `(tactic| (lit_goal; exact ⟨by pre_tac, by decide, by decide⟩))

/-- The state name after an odd head: one of the three alternatives of `LStem`. -/
theorem lft_state_lstem (h : String) (hh : LHead h) (s : State) :
    LStem (h ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨hp, h1, h2⟩ := hh
  have good : ∀ x y : String, NoStartIn ("L" ++ x) "LFT1.END.LFT1D" →
      NoStartIn ("L" ++ x) "LFT1D" → LStem (h ++ ("L" ++ x ++ y)) := by
    intro x y hx1 hx2
    refine Or.inl ⟨h ++ ("L" ++ x), y, ⟨?_, noStartIn_append h1 hx1, noStartIn_append h2 hx2⟩,
      by simp only [String.append_assoc]⟩
    rw [← String.append_assoc]
    exact Pre.append hp x
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases m with
  | q c =>
    have e : ("LFT1.q" : String) = "L" ++ "FT1.q" := by decide
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by decide) (by decide)
  | header =>
    have e : ("LFT1.H" : String) = "L" ++ "FT1.H" ++ "" := by decide
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by decide) (by decide)
  | final key =>
    cases key with
    | D =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      exact Or.inr (Or.inl ⟨h, "", ⟨hp, h1, h2⟩, by
        rw [show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" ++ "" by decide]⟩)
    | T =>
      have e : ("LFT1.END." ++ "LFT1T" : String) = "L" ++ "FT1.END.LFT1T" ++ "" := by decide
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by decide) (by decide)
    | dormantBad =>
      have e : ("LFT1.END." ++ "dormant-bad" : String) =
          "L" ++ "FT1.END.dormant-bad" ++ "" := by decide
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by decide) (by decide)

/-- An odd head followed by the key `LFT1D`. -/
theorem lft_keyD_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1D") :=
  Or.inr (Or.inr ⟨h, "", hh, by simp⟩)

/-- An odd head followed by the key `LFT1T`. -/
theorem lft_keyT_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1T") := by
  obtain ⟨hp, h1, h2⟩ := hh
  have e : ("LFT1T" : String) = "L" ++ "FT1T" := by decide
  refine Or.inl ⟨h ++ "LFT1T", "", ⟨?_, noStartIn_append h1 (by decide),
    noStartIn_append h2 (by decide)⟩, by simp⟩
  rw [e, ← String.append_assoc]
  exact Pre.append hp _

/-- Membership of a literal in a literal list, read off by its position: the head constructor
where the literals agree, the tail constructor where they differ. -/
macro "famf_lft_mem" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- The odd reset head: `c43-r1-reset-start[o,L` is a stem of `fRest`, and neither renaming
pattern starts inside the head. -/
theorem resetHead_odd : LHead "c43-r1-reset-start[o," := by
  have h1 : NoStartIn "c43-r1-reset-start[o," "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-reset-start[o," "LFT1D" := by decide
  refine ⟨?_, h1, h2⟩
  simp only [String.reduceAppend]
  exact Pre.of_sep (fRest_sep _ (by unfold fRest; famf_lft_mem))

/-- A literal that begins with a stem `p` of `fRest` and in which neither renaming pattern can
start is rename-stable. -/
theorem lftGood_of_rest {p ℓ : String} (hp : p ∈ fRest) (hpre : p.toList <+: ℓ.toList)
    (h1 : NoStartIn ℓ "LFT1.END.LFT1D") (h2 : NoStartIn ℓ "LFT1D") : LftGood ℓ :=
  ⟨Pre.intro (fRest_sep p hp) hpre, h1, h2⟩

/-- Peel a folded LIFT_1 spelling: a rename-stable literal head, or an odd literal head followed
by a state name. -/
macro "np_lstem_tac" : tactic =>
  `(tactic| repeat (first
      | (lit_goal; exact LStem.lit ⟨by stem_lit, by decide, by decide⟩)
      | (with_reducible refine lft_state_lstem _ ?_ _; lhead_tac)
      | apply LStem.append))

/-- Fold the literal pieces (the state names stay opaque) and peel. -/
macro "lft_fold" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, ← String.append_assoc,
      String.reduceAppend]); np_lstem_tac))

/-- **Copy spelling keeps the stem.**  The two LFT1 renamings cannot touch a good literal or
an odd head, they write `LFT.<n>` / `LFT<n>` after an odd head, and the mode suffix only
appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  have hname : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
      ∃ r, Tile.Construction.Passes.Lift.CopyFamily.passName j = "L" ++ r ∧
          NoStartIn ("L" ++ r) "LFT1D" := by
    intro j
    refine ⟨"FT." ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_, ?_⟩
    · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
      rw [← String.append_assoc, show ("L" ++ "FT." : String) = "LFT." by decide]
    · revert j; decide
  have hkey : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass, ∃ r,
      Tile.Construction.Passes.Lift.CopyFamily.passKey j = "L" ++ r := by
    intro j
    refine ⟨"FT" ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_⟩
    unfold Tile.Construction.Passes.Lift.CopyFamily.passKey
    rw [← String.append_assoc, show ("L" ++ "FT" : String) = "LFT" by decide]
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  rcases h with ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ | ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩ |
    ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩
  · obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
    obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by decide) h2
    rw [ht1, ht2]
    exact (((Stem.lit hs).append _).append _).append _
  · obtain ⟨r, hr, hn⟩ := hname j
    obtain ⟨t1, ht1⟩ := replace_hit h rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) h1
    rw [ht1, hr, ← @String.append_assoc h ("L" ++ r) t1]
    obtain ⟨t2, ht2⟩ := replace_keep (h ++ ("L" ++ r)) t1 "LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passKey j) (by decide) (noStartIn_append h2 hn)
    rw [ht2]
    have hst : Stem (h ++ ("L" ++ r)) := by
      rw [← String.append_assoc]
      exact (Stem.lit hp).append r
    exact ((hst.append _).append _).append _
  · have hk : NoStartIn (h ++ "LFT1D") "LFT1.END.LFT1D" := noStartIn_append h1 (by decide)
    obtain ⟨t1, ht1⟩ := replace_keep (h ++ "LFT1D") rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j) (by decide) hk
    rw [← String.append_assoc, ht1, @String.append_assoc h "LFT1D" t1]
    obtain ⟨t2, ht2⟩ := replace_hit h t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by decide) h2
    obtain ⟨r, hr⟩ := hkey j
    rw [ht2, hr]
    have hst : Stem (h ++ ("L" ++ r ++ t2)) := stem_L hp _ _
    exact (hst.append _).append _

/-! ## LIFT_1 source labels -/

/-- Every LIFT_1 north17 station port: parity, then (at parity `o`) the state name. -/
theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    cases p <;>
      (dsimp only
          [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          paritySpell]
       lft_fold)
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
       lft_fold)

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; lft_fold)

/-- The station reset start: the token is `LFT1D`, `LFT1T`, `dormant-bad` or
`dormant-<state name>`. -/
theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  cases p
  · dsimp only [resetStartSpell, paritySpell]
    lft_fold
  · dsimp only [resetStartSpell, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    dsimp only [resetTokenSpell]
    split
    · exact lft_keyD_lstem _ resetHead_odd
    · exact lft_keyT_lstem _ resetHead_odd
    · lft_fold
    · lft_fold

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  cases p
  · dsimp only [resetStart, paritySpell]
    lft_fold
  · dsimp only [resetStart, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    cases k
    · exact lft_keyD_lstem _ resetHead_odd
    · exact lft_keyT_lstem _ resetHead_odd

/-- A keyed route label is rename-stable as soon as its `c43-r1-<family>` head is. -/
theorem routeLabel_lstem (k : RouteKey) (family : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family)) : LStem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact LStem.lit h | apply LStem.append)

/-- A keyed route label of the family `edge`: rename-stable at its first field. -/
theorem routeLabel_lstem1 (k : RouteKey) (family f0 : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family ++ "[" ++ f0)) :
    LStem (routeLabel k family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  simp only [routeLabel, keyed, hr, ← String.append_assoc]
  repeat (first | exact LStem.lit h | apply LStem.append)

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  have hpre : ("c43-r1-edge[t" : String).toList <+:
      ("c43-r1-edge[tail" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-edge[tail" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-edge[tail" "LFT1D" := by decide
  refine routeLabel_lstem1 _ _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  have hpre : ("c43-r1-reset-t" : String).toList <+:
      ("c43-r1-reset-tail-fork" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-reset-tail-fork" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-reset-tail-fork" "LFT1D" := by decide
  refine routeLabel_lstem _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  have hpre : ("c43-r1-reset-l" : String).toList <+:
      ("c43-r1-reset-lower" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-reset-lower" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-reset-lower" "LFT1D" := by decide
  refine routeLabel_lstem _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  have hpre : ("c43-r1-edge[l" : String).toList <+:
      ("c43-r1-edge[lower" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-edge[lower" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-edge[lower" "LFT1D" := by decide
  refine routeLabel_lstem1 _ _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  have hpre : ("c43-r1-reset-w" : String).toList <+:
      ("c43-r1-reset-west-in" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-reset-west-in" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-reset-west-in" "LFT1D" := by decide
  refine routeLabel_lstem _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  have hpre : ("c43-r1-edge[w" : String).toList <+:
      ("c43-r1-edge[west" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-edge[west" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-edge[west" "LFT1D" := by decide
  refine routeLabel_lstem1 _ _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  have hpre : ("c43-r1-reset-a" : String).toList <+:
      ("c43-r1-reset-arrive" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-reset-arrive" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-reset-arrive" "LFT1D" := by decide
  refine routeLabel_lstem _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  have hpre : ("c43-r1-reset-u" : String).toList <+:
      ("c43-r1-reset-upper" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-reset-upper" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-reset-upper" "LFT1D" := by decide
  refine routeLabel_lstem _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  have hpre : ("c43-r1-edge[h" : String).toList <+:
      ("c43-r1-edge[head" : String).toList := by decide
  have h1 : NoStartIn "c43-r1-edge[head" "LFT1.END.LFT1D" := by decide
  have h2 : NoStartIn "c43-r1-edge[head" "LFT1D" := by decide
  refine routeLabel_lstem1 _ _ _ _ ?_
  simp only [String.reduceAppend]
  exact lftGood_of_rest (by unfold fRest; famf_lft_mem) hpre h1 h2

/-- The LIFT_1 receiver launch `lo[<parity>,<parity>:kLFT.2,3]`. -/
theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
  generalize p.flip = q
  cases q <;> (dsimp only [paritySpell]; lft_fold)

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  dsimp only [shearLabel]
  lft_fold

/-! ## Face predicates on tiles and placed lists -/

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic
variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

/-! ### The +7 shear -/

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

/-! ## LIFT_1 stations -/

/-- Close a `TileIn LStem` goal for a two-face tile of north17 ports. -/
macro "np_north2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | np_north2_tac
      | (intro i _; np_north2_tac)

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; np_north2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; np_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by np_north2_tac)

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-! ## LIFT_1 keyed routes -/

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn LStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : LStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : LStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

/-! ## LFT.2/3 copy passes -/

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn Stem (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                        t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_stem (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        Stem (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · generalize p.flip = q
    cases q <;> (dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
                    paritySpell]; fold_stem)
  · simp only [Tile.Construction.Travel.TrvRoute.trvLaunch]
    exact FTrv.trv_lo_stem _ _ _

theorem allIn_copyOrderedPass (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _ (allIn_stationPiece p _ b)
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _ (allIn_routePieceN p .D _))
      (copy_nextLaunch_stem p j mu)

/-! ## The headline -/

/-- **LFT stems.** Every present face of every generator tile of the R5 LFT
String family — the sheared LIFT_1 stations and keyed routes, and the
sheared LFT.2/3 copy passes — carries a label that begins with a separating
literal stem.  LIFT_1 labels have rename-stable literal heads
(`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`,
`c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the
mode suffix only appends, the receiver launch is a north17 port, and the
shear adds only `c43-r1-shear[` bridge labels. -/
theorem lft_stem :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h

end FLft

end Tile.Construction.Family.OwnedFamF

#print axioms Tile.Construction.Family.OwnedFamF.FLft.copySpell_stem
#print axioms Tile.Construction.Family.OwnedFamF.FLft.lft_stem
