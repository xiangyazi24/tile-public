/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.SelectClassifier

@[expose] public section


/-! Four source store templates and the String cancellation needed by the
physical SELECT decoder. No state-name array or tile stock is enumerated. -/
set_option autoImplicit false
namespace Tile.Construction.Native.SelectClassifier

/-- The four actual store classes normalize to these source templates.
Only the class-indexed template lookup is evaluated, not station names. -/
def storeTemplate (odd bp : Bool) : String :=
  if odd then
    if bp then "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]"
    else "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]"
  else
    if bp then "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]"
    else "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]"

/-- Move a bounded source lookup to the list representation without unfolding
an array literal or evaluating its size in the certificate term. -/
private theorem template_lookup_of_list (templates : Array (Nat × Bool × String))
    (i : Nat) (value : Nat × Bool × String)
    (h : templates.toList[i]? = some value) : templates[i]? = some value :=
  (Array.getElem?_toList (xs := templates) (i := i)).symm.trans h

/-! Each certificate reduces only the list prefix ending at its source slot.
The source array remains a named constant in every certificate term. -/

private theorem even_template_112 :
    Tile.Construction.Family.SelectSpelling.evenTemplates[112]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

private theorem even_template_184 :
    Tile.Construction.Family.SelectSpelling.evenTemplates[184]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

private theorem odd_template_116 :
    Tile.Construction.Family.SelectSpelling.oddTemplates[116]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]") := by
  apply template_lookup_of_list
  rfl

private theorem odd_template_194 :
    Tile.Construction.Family.SelectSpelling.oddTemplates[194]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]") := by
  apply template_lookup_of_list
  rfl

/-- The source renderer with its four arrays supplied as parameters. This
private abstraction permits reduction of its control flow without exposing the
generated name arrays to equality-transport proofs. -/
private def sourceRenderer (templates : Array (Nat × Bool × String))
    (privateLabels keyNames stationNames : Array String) (l : Nat × List Nat) :
    Option String := do
  if let some (arity, keyMode, template) := templates[l.1]? then
    let names := if keyMode then keyNames else stationNames
    match l.2, arity with
    | [], 0 => return template
    | [a], 1 =>
      let x ← names[a]?
      return template.replace "{0}" x
    | [a, b], 2 =>
      let x ← names[a]?
      let y ← names[b]?
      return (template.replace "{0}" x).replace "{1}" y
    | _, _ => none
  else if l.2.isEmpty then
    privateLabels[l.1 - templates.size]?
  else none

/-- A store template selects the station array and performs two substitutions.
All arrays remain variables while this control-flow equation is checked. -/
private theorem sourceRenderer_store (templates : Array (Nat × Bool × String))
    (privateLabels keyNames stationNames : Array String) (c s t : Nat) (text : String)
    (h : templates[c]? = some (2, false, text)) :
    sourceRenderer templates privateLabels keyNames stationNames (c, [s,t]) =
      (do
        let a ← stationNames[s]?
        let b ← stationNames[t]?
        pure ((text.replace "{0}" a).replace "{1}" b)) := by
  unfold sourceRenderer
  dsimp only
  rw [h]
  rfl

/-- Reduction of the source renderer at the actual four store classes;
state-name lookup stays symbolic and can fail for arbitrary numeric rows. -/
private theorem nativeSpell_store_eq (odd bp : Bool) (s t : Nat) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) =
      (do
        let a ← Tile.Construction.Family.SelectSpelling.stationNames[s]?
        let b ← Tile.Construction.Family.SelectSpelling.stationNames[t]?
        pure (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) := by
  have ht : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[storeClass odd bp]? =
      some (2, false, storeTemplate odd bp) := by
    cases odd <;> cases bp
    · change Tile.Construction.Family.SelectSpelling.evenTemplates[112]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]")
      exact even_template_112
    · change Tile.Construction.Family.SelectSpelling.evenTemplates[184]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]")
      exact even_template_184
    · change Tile.Construction.Family.SelectSpelling.oddTemplates[116]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]")
      exact odd_template_116
    · change Tile.Construction.Family.SelectSpelling.oddTemplates[194]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]")
      exact odd_template_194
  exact sourceRenderer_store
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates else
                    Tile.Construction.Family.SelectSpelling.evenTemplates)
    (if odd then Tile.Construction.Family.SelectSpelling.oddPrivate else
                    Tile.Construction.Family.SelectSpelling.evenPrivate)
    Tile.Construction.Family.SelectSpelling.keyNames
        Tile.Construction.Family.SelectSpelling.stationNames
    (storeClass odd bp) s t (storeTemplate odd bp) ht

/-- Structural successful store spelling: two source-name witnesses and
exact substitution. The statement keeps the large source array opaque. -/
theorem nativeSpell_store (odd bp : Bool) (s t : Nat) (v : String) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) = some v ↔
      ∃ a, Tile.Construction.Family.SelectSpelling.stationNames[s]? = some a ∧
        ∃ b, Tile.Construction.Family.SelectSpelling.stationNames[t]? = some b ∧
          ((storeTemplate odd bp).replace "{0}" a).replace "{1}" b = v := by
  rw [nativeSpell_store_eq]
  change (Tile.Construction.Family.SelectSpelling.stationNames[s]?.bind fun a =>
    Tile.Construction.Family.SelectSpelling.stationNames[t]?.bind fun b =>
      some (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) = some v ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]

end Tile.Construction.Native.SelectClassifier
#print axioms Tile.Construction.Native.SelectClassifier.nativeSpell_store
