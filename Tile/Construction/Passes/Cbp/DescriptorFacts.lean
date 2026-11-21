/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.StoreDescriptorCases
public import Tile.Construction.Family.SelectSpelling

@[expose] public section


/-!
# CBP namespace and exact store cases from the actual descriptor arrays

Each public array is definitionally the erasure of its descriptor tree.
The generic array lookup theorem connects that API to constructor facts.
The namespace and store consumers share these same descriptors; no Python
comparison, ASCII-array check, or old codebook theorem is a Lean premise.
-/

set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp
namespace Tile.Construction.Select.StoreSpelling
open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- The exact template-case conclusion used by Class, Bit, and StockSpell. -/
theorem template_lookup_cases (odd : Bool) (c ar : Nat) (km : Bool) (t : String)
    (h : (if odd then oddTemplates else evenTemplates)[c]? = some (ar, km, t)) :
    (∃ qc ∈ qHeads, ∃ R, t = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ sh ∈ storeShapes odd, sh.1 = c ∧ ar = 2 ∧ km = false ∧
      t.toList = shapeChars sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2) := by
  apply descriptor_template_cases
  cases odd
  · exact template_array_shape evenTemplatesDescTree h
  · exact template_array_shape oddTemplatesDescTree h

/-- The exact private-case conclusion used by both Class and Bit. -/
theorem private_lookup_cases (odd : Bool) (j : Nat) (v : String)
    (h : (if odd then oddPrivate else evenPrivate)[j]? = some v) :
    (∃ qc ∈ qHeads, ∃ R, v = "c43-r1-BF0" ++ String.ofList qc ++ R) ∨
    (∃ R, v = "c43-r1-FUP0" ++ R) ∨ (∃ R, v = "c43-r1-n" ++ R) := by
  have hd : ∃ descriptor : Private, v = descriptor.render := by
    cases odd
    · exact private_array_descriptor evenPrivateDescTree h
    · exact private_array_descriptor oddPrivateDescTree h
  obtain ⟨descriptor, rfl⟩ := hd
  exact descriptor_private_cases descriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts
open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- The original namespace predicate, copied without strengthening or loss. -/
def Pre (pfx label : String) : Prop := ∃ rest, label = pfx ++ rest

def cbpLft (odd : Bool) : String :=
  if odd then "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]"
  else "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]"

def CBPNative (x : String) : Prop :=
  Pre "c43-r1-BF0:" x ∨ Pre "c43-r1-FUP0:" x ∨ x = cbpLft false ∨ x = cbpLft true

def CBPCodebookNamespaced : Prop :=
  (∀ (odd : Bool) (i : Nat) (t : Nat × Bool × String),
      (if odd then oddTemplates else evenTemplates)[i]? = some t →
        Pre "c43-r1-BF0:" t.2.2) ∧
  (∀ (odd : Bool) (i : Nat) (x : String),
      (if odd then oddPrivate else evenPrivate)[i]? = some x → CBPNative x)

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts

#check Tile.Construction.Select.StoreSpelling.template_lookup_cases
#check Tile.Construction.Select.StoreSpelling.private_lookup_cases
#check Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced
#print axioms Tile.Construction.Select.StoreSpelling.template_lookup_cases
#print axioms Tile.Construction.Select.StoreSpelling.private_lookup_cases
#print axioms Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced
