/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1SpellChars
public import Tile.Section4.U4.FrozenFrames

@[expose] public section


/-!
# Labels outside the fine odd Q6SER namespace: the predicate `Off`

`oddHeadsC` is the list of the 43 fine odd Q6SER heads (`OwnedZ10B.oddHeads`), written as
character lists; the equality with the string list is proved where both are in scope
(`Q6eTypedOwned.oddHeads_eq`).

`Off ℓ`: no head is a prefix of `ℓ` followed by anything.  The "followed by anything" makes the
predicate stable under every operation of the spelling grammar:

* `Off.append`: appending (arguments after the stem, the `#side0` tag, a frame suffix);
* `Off.wrap`: the `z9-down[z9-down[ … ]]` wrapper of a tail station (the wrapped heads of the
  list are exactly the wrapper followed by another head of the list, `wrap_fact`);
* `Off.frame`: the frozen-frame suffix.

A closed stem is `Off` when it is prefix-incomparable with every head (`SepC`, `off_of_sep`).
The comparison is made on character lists, where the kernel does no UTF-8 work: the
tactic `off_lit` turns a goal `Off "literal"` into one `Eq.refl` (literal against
`String.ofList` of its characters) and one `decide` of `SepC`, both checked by the kernel only.
`off_tac` peels a left-associated spelling down to its literal stem.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6eTypedOff

open Tile.Section4.U4

/-- The 43 fine heads of the odd Q6SER station labels (role, parity `o`, name root `Q6SER.`),
as character lists.  Same entries, same order, as `OwnedZ10B.oddHeads`. -/
def oddHeadsC : List (List Char) :=
  [chars% "c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,q[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,d[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,store[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,np[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[base,return[o,o:kQ6SER.",
   chars% "c43-r1-north[north17[bridge,o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   chars% "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
   chars% "c43-r1-Q6SER[entry-route]",
   chars% "c43-r1-guide-in[o,Q6SER.",
   chars% "c43-r1-edge[guide,o,Q6SER.",
   chars% "c43-r1-guide-fork[o,Q6SER.",
   chars% "c43-r1-reset-start[o,Q6SER-complete]",
   chars% "c43-r1-reset-start[o,dormant-Q6SER.",
   chars% "c43-r1-Q6SER-double-in[o,Q6SER.",
   chars% "c43-r1-Q6SER-double-out[o,Q6SER.",
   chars% "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   chars% "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   chars% "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   chars% "c43-r1-Q6SER[backwrite,o,",
   chars% "c43-r1-edge[Q6SER,backwrite,o,"]

/-- The double `downlabel` wrapper of a tail station. -/
def wrapC : List Char := chars% "z9-down[z9-down["

/-- **`ℓ` followed by anything has no fine odd Q6SER head.** -/
def Off (ℓ : String) : Prop :=
  ∀ (rest : List Char), ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList ++ rest

/-- A character stem prefix-incomparable with every fine odd head. -/
def SepC (p : List Char) : Prop := ∀ c ∈ oddHeadsC, ¬ p <+: c ∧ ¬ c <+: p

instance (p : List Char) : Decidable (SepC p) := by
  unfold SepC; infer_instance

/-- A string that is `String.ofList` of a separating stem is `Off`. -/
theorem off_of_sep (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : SepC pc) :
    Off p := by
  intro rest c hc hpre
  subst hp
  rw [String.toList_ofList] at hpre
  obtain ⟨h1, h2⟩ := h c hc
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append pc rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

/-- `Off` is stable under appending. -/
theorem Off.append {ℓ : String} (h : Off ℓ) (x : String) : Off (ℓ ++ x) := by
  intro rest c hc hpre
  rw [String.toList_append, List.append_assoc] at hpre
  exact h _ c hc hpre

/-- The label itself has no fine odd head. -/
theorem Off.clear {ℓ : String} (h : Off ℓ) : ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList := by
  intro c hc hpre
  apply h [] c hc
  rw [List.append_nil]
  exact hpre

/-- `Off` survives every frozen frame (a frame only appends its suffix). -/
theorem Off.frame {ℓ : String} (h : Off ℓ) (j : Fin 4) :
    ∀ c ∈ oddHeadsC, ¬ c <+: (FrozenFrames.label j ℓ).toList :=
  (h.append (FrozenFrames.suffix j)).clear

/-- **The wrapped heads of the list are the wrapper followed by a head of the list**; no head
is a prefix of the wrapper. -/
theorem wrap_fact : ∀ c ∈ oddHeadsC,
    ¬ c <+: wrapC ∧ (wrapC <+: c → c.drop 16 ∈ oddHeadsC) := by
  decide +kernel

theorem wrapC_length : wrapC.length = 16 := by decide

/-- **`Off` survives the `z9-down[z9-down[ … ]]` wrapper.** -/
theorem Off.wrap {ℓ : String} (h : Off ℓ) : Off ("z9-down[z9-down[" ++ ℓ ++ "]]") := by
  have hz : ("z9-down[z9-down[" : String) = String.ofList wrapC := by kernel_rfl
  intro rest c hc hpre
  rewrite [hz, String.toList_append, String.toList_append, String.toList_ofList] at hpre
  simp only [List.append_assoc] at hpre
  obtain ⟨hn, hw⟩ := wrap_fact c hc
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append wrapC _) with h' | h'
  · exact hn h'
  · have hmem := hw h'
    obtain ⟨t, rfl⟩ := h'
    have hd : (wrapC ++ t).drop 16 = t := by
      rw [← wrapC_length, List.drop_left]
    rw [hd] at hmem
    exact h _ t hmem ((List.prefix_append_right_inj wrapC).mp hpre)

open Lean Elab Tactic Meta in
/-- Close `Off "literal"`: the literal is `String.ofList` of its characters (`Eq.refl`), and the
characters separate from every head (`decide`); both are checked by the kernel only. -/
elab "off_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Off 1 do throwError "off_lit: the goal is not `Off _`"
  let lit := t.appArg!.consumeMData
  let .lit (.strVal s) := lit | throwError "off_lit: the argument is not a string literal"
  let cs := toExpr s.toList
  let hp ← mkEqRefl lit
  let h ← mkDecideProof (mkApp (mkConst ``SepC) cs)
  g.assign (mkApp4 (mkConst ``off_of_sep) lit cs hp h)

/-- Peel a left-associated spelling down to its literal stem. -/
macro "off_tac" : tactic =>
  `(tactic| repeat (first
      | off_lit
      | apply Off.append))

/-- Two sanity checks of the tactic and of the head list: an even LO stem is `Off`; so is an
odd PROBE stem (the name root is `PROBE6.`, not `Q6SER.`). -/
example : Off "c43-r1-north[north17[base,lo[e,e:k" := by off_lit

example (x : String) : Off ("c43-r1-north[north17[base,lo[o,o:kP" ++ x ++ "]]") := by off_tac

end Tile.Section4.Round3.Q6eTypedOff

#print axioms Tile.Section4.Round3.Q6eTypedOff.off_of_sep
#print axioms Tile.Section4.Round3.Q6eTypedOff.wrap_fact
#print axioms Tile.Section4.Round3.Q6eTypedOff.Off.wrap
#print axioms Tile.Section4.Round3.Q6eTypedOff.Off.frame
