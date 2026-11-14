/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeSelectClassifier

@[expose] public section


/-! Four source store templates and the String cancellation needed by the
physical SELECT decoder. No state-name array or tile stock is enumerated. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5NativeSelectClassifier
open Tile.Section4.U4

/-- Equal entry labels with a common source wrapper recover its payload. -/
theorem entry_payload_eq (pre post s t : String)
    (h : pre ++ s ++ post = pre ++ t ++ post) : s = t := by
  exact (String.append_right_inj pre).mp ((String.append_left_inj post).mp h)

/-- Once the entry source payload is recovered, the fixed store field
separates written bits regardless of the target payloads. -/
theorem store_field_bit_unique (pre s t u : String) (bp bp' : Bool)
    (h : pre ++ s ++ ",0," ++ (if bp then "1," else "0,") ++ t =
      pre ++ s ++ ",0," ++ (if bp' then "1," else "0,") ++ u) : bp = bp' := by
  simp only [String.append_assoc, String.append_right_inj] at h
  cases bp <;> cases bp' <;> try rfl
  · have hc := congrArg (fun z : String => z.toList.head?) h
    simp only [String.toList_append] at hc
    change (some '0' : Option Char) = some '1' at hc
    exact False.elim ((by decide : (some '0' : Option Char) ≠ some '1') hc)
  · have hc := congrArg (fun z : String => z.toList.head?) h
    simp only [String.toList_append] at hc
    change (some '1' : Option Char) = some '0' at hc
    exact False.elim ((by decide : (some '1' : Option Char) ≠ some '0') hc)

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
private theorem even_template_101 :
    FamilySelectSpelling.evenTemplates[101]? =
      some (1, false, "c43-r1-BF0:north[north17[base,sa[e,e:k{0},0]]]") := by
  apply template_lookup_of_list
  rfl

private theorem even_template_112 :
    FamilySelectSpelling.evenTemplates[112]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

private theorem even_template_184 :
    FamilySelectSpelling.evenTemplates[184]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

private theorem odd_template_105 :
    FamilySelectSpelling.oddTemplates[105]? =
      some (1, false, "c43-r1-BF0:north[north17[base,sa[o,o:k{0},0]]]") := by
  apply template_lookup_of_list
  rfl

private theorem odd_template_116 :
    FamilySelectSpelling.oddTemplates[116]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]") := by
  apply template_lookup_of_list
  rfl

private theorem odd_template_194 :
    FamilySelectSpelling.oddTemplates[194]? =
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

/-- An entry template selects the station array and performs one substitution. -/
private theorem sourceRenderer_entry (templates : Array (Nat × Bool × String))
    (privateLabels keyNames stationNames : Array String) (c s : Nat) (text : String)
    (h : templates[c]? = some (1, false, text)) :
    sourceRenderer templates privateLabels keyNames stationNames (c, [s]) =
      (do
        let a ← stationNames[s]?
        pure (text.replace "{0}" a)) := by
  unfold sourceRenderer
  dsimp only
  rw [h]
  rfl

/-- Reduction of the source renderer at the actual four store classes;
state-name lookup stays symbolic and can fail for arbitrary numeric rows. -/
private theorem nativeSpell_store_eq (odd bp : Bool) (s t : Nat) :
    FamilySelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) =
      (do
        let a ← FamilySelectSpelling.stationNames[s]?
        let b ← FamilySelectSpelling.stationNames[t]?
        pure (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) := by
  have ht : (if odd then FamilySelectSpelling.oddTemplates
      else FamilySelectSpelling.evenTemplates)[storeClass odd bp]? =
      some (2, false, storeTemplate odd bp) := by
    cases odd <;> cases bp
    · change FamilySelectSpelling.evenTemplates[112]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]")
      exact even_template_112
    · change FamilySelectSpelling.evenTemplates[184]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]")
      exact even_template_184
    · change FamilySelectSpelling.oddTemplates[116]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]")
      exact odd_template_116
    · change FamilySelectSpelling.oddTemplates[194]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]")
      exact odd_template_194
  exact sourceRenderer_store
    (if odd then FamilySelectSpelling.oddTemplates else FamilySelectSpelling.evenTemplates)
    (if odd then FamilySelectSpelling.oddPrivate else FamilySelectSpelling.evenPrivate)
    FamilySelectSpelling.keyNames FamilySelectSpelling.stationNames
    (storeClass odd bp) s t (storeTemplate odd bp) ht

/-- Source entry template, with the same station-name payload as the store. -/
def entryTemplate (odd : Bool) : String :=
  if odd then "c43-r1-BF0:north[north17[base,sa[o,o:k{0},0]]]"
  else "c43-r1-BF0:north[north17[base,sa[e,e:k{0},0]]]"

/-- The source entry renderer keeps only the source state-name lookup;
this is the matching equation used before cancelling the store's source. -/
private theorem nativeSpell_entry_eq (odd : Bool) (s : Nat) :
    FamilySelectSpelling.nativeSpell? odd ((if odd then 105 else 101), [s]) =
      (do
        let a ← FamilySelectSpelling.stationNames[s]?
        pure ((entryTemplate odd).replace "{0}" a)) := by
  have ht : (if odd then FamilySelectSpelling.oddTemplates
      else FamilySelectSpelling.evenTemplates)[if odd then 105 else 101]? =
      some (1, false, entryTemplate odd) := by
    cases odd
    · change FamilySelectSpelling.evenTemplates[101]? =
        some (1, false,
          "c43-r1-BF0:north[north17[base,sa[e,e:k{0},0]]]")
      exact even_template_101
    · change FamilySelectSpelling.oddTemplates[105]? =
        some (1, false,
          "c43-r1-BF0:north[north17[base,sa[o,o:k{0},0]]]")
      exact odd_template_105
  exact sourceRenderer_entry
    (if odd then FamilySelectSpelling.oddTemplates else FamilySelectSpelling.evenTemplates)
    (if odd then FamilySelectSpelling.oddPrivate else FamilySelectSpelling.evenPrivate)
    FamilySelectSpelling.keyNames FamilySelectSpelling.stationNames
    (if odd then 105 else 101) s (entryTemplate odd) ht

/-- Structural successful store spelling: two source-name witnesses and
exact substitution. The statement keeps the large source array opaque. -/
theorem nativeSpell_store (odd bp : Bool) (s t : Nat) (v : String) :
    FamilySelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) = some v ↔
      ∃ a, FamilySelectSpelling.stationNames[s]? = some a ∧
        ∃ b, FamilySelectSpelling.stationNames[t]? = some b ∧
          ((storeTemplate odd bp).replace "{0}" a).replace "{1}" b = v := by
  rw [nativeSpell_store_eq]
  change (FamilySelectSpelling.stationNames[s]?.bind fun a =>
    FamilySelectSpelling.stationNames[t]?.bind fun b =>
      some (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) = some v ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]

/-- Structural successful entry spelling, sharing the source-name witness
that appears in the store equation. -/
theorem nativeSpell_entry (odd : Bool) (s : Nat) (v : String) :
    FamilySelectSpelling.nativeSpell? odd ((if odd then 105 else 101), [s]) = some v ↔
      ∃ a, FamilySelectSpelling.stationNames[s]? = some a ∧
        (entryTemplate odd).replace "{0}" a = v := by
  rw [nativeSpell_entry_eq]
  change (FamilySelectSpelling.stationNames[s]?.bind fun a =>
    some ((entryTemplate odd).replace "{0}" a)) = some v ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]

end Tile.Section4.Round3.R5NativeSelectClassifier
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.entry_payload_eq
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.store_field_bit_unique
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.nativeSpell_store

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.nativeSpell_entry
