/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.LocatedTree

@[expose] public section


/-!
# Shared CBP namespace and store-class grammar

Non-store templates fix one of the fourteen separating heads. Store
constructors determine the source class ordinal and all store fields together;
they cannot be placed at an unrelated class index. Route-private labels are
non-store BF0 labels, FUP0 labels, or the two exact LFT entries.

The same descriptor is intended to supply both namespace and store-class
consumers. No constructor accepts a whole unclassified spelling or a proof
that a generated array happens to pass a census.
-/

set_option autoImplicit false
namespace Tile.Checker.CBPDescriptor

/-- Non-store role heads, after the BF0 namespace delimiter. -/
inductive Head where
  | edge
  | guide
  | northb
  | northc
  | northd
  | northe
  | northl
  | northn
  | northo
  | northq
  | northr
  | northsa
  | bridge
  | reset
  deriving DecidableEq

/-- The role-specific portion after the colon. -/
def Head.suffix : Head → String
  | .edge => "e"
  | .guide => "g"
  | .northb => "north[north17[base,b"
  | .northc => "north[north17[base,c"
  | .northd => "north[north17[base,d"
  | .northe => "north[north17[base,e"
  | .northl => "north[north17[base,l"
  | .northn => "north[north17[base,n"
  | .northo => "north[north17[base,o"
  | .northq => "north[north17[base,q"
  | .northr => "north[north17[base,r"
  | .northsa => "north[north17[base,sa"
  | .bridge => "north[north17[br"
  | .reset => "r"

/-- A non-store head always retains its namespace delimiter. -/
def Head.text (h : Head) : String := ":" ++ h.suffix

/-- The twenty source store roles, separated by parity, read/write bits and
store tail; the class ordinal is a projection of this role. -/
inductive StoreRole : Bool → Type where
  | e_r0_w0_sa_sb : StoreRole false
  | e_r0_w0_sb_sc : StoreRole false
  | e_r0_w1_sa_sb : StoreRole false
  | e_r0_w1_sb_sc : StoreRole false
  | e_r1_w0_sa_sb : StoreRole false
  | e_r1_w0_sb_sc : StoreRole false
  | e_r1_w1_sa_sb : StoreRole false
  | e_r1_w1_sb_sc : StoreRole false
  | o_r0_w0_sb_sc : StoreRole true
  | o_r0_w0_sa_sa2 : StoreRole true
  | o_r0_w0_sa_sb : StoreRole true
  | o_r0_w1_sb_sc : StoreRole true
  | o_r0_w1_sa_sa2 : StoreRole true
  | o_r0_w1_sa_sb : StoreRole true
  | o_r1_w0_sb_sc : StoreRole true
  | o_r1_w0_sa_sa2 : StoreRole true
  | o_r1_w0_sa_sb : StoreRole true
  | o_r1_w1_sb_sc : StoreRole true
  | o_r1_w1_sa_sa2 : StoreRole true
  | o_r1_w1_sa_sb : StoreRole true

/-- The original class index associated with a store role. -/
def StoreRole.classIndex : {odd : Bool} → StoreRole odd → Nat
  | _, .e_r0_w0_sa_sb => 112
  | _, .e_r0_w0_sb_sc => 123
  | _, .e_r0_w1_sa_sb => 184
  | _, .e_r0_w1_sb_sc => 185
  | _, .e_r1_w0_sa_sb => 235
  | _, .e_r1_w0_sb_sc => 236
  | _, .e_r1_w1_sa_sb => 286
  | _, .e_r1_w1_sb_sc => 287
  | _, .o_r0_w0_sb_sc => 7
  | _, .o_r0_w0_sa_sa2 => 116
  | _, .o_r0_w0_sa_sb => 127
  | _, .o_r0_w1_sb_sc => 138
  | _, .o_r0_w1_sa_sa2 => 194
  | _, .o_r0_w1_sa_sb => 195
  | _, .o_r1_w0_sb_sc => 196
  | _, .o_r1_w0_sa_sa2 => 251
  | _, .o_r1_w0_sa_sb => 252
  | _, .o_r1_w1_sb_sc => 253
  | _, .o_r1_w1_sa_sa2 => 308
  | _, .o_r1_w1_sa_sb => 309

/-- Parity, read bit, write bit and tail of a source store role. -/
def StoreRole.fields : {odd : Bool} → StoreRole odd → String × Bool × Bool × String
  | _, .e_r0_w0_sa_sb => ("e", false, false, "sa-sb")
  | _, .e_r0_w0_sb_sc => ("e", false, false, "sb-sc")
  | _, .e_r0_w1_sa_sb => ("e", false, true, "sa-sb")
  | _, .e_r0_w1_sb_sc => ("e", false, true, "sb-sc")
  | _, .e_r1_w0_sa_sb => ("e", true, false, "sa-sb")
  | _, .e_r1_w0_sb_sc => ("e", true, false, "sb-sc")
  | _, .e_r1_w1_sa_sb => ("e", true, true, "sa-sb")
  | _, .e_r1_w1_sb_sc => ("e", true, true, "sb-sc")
  | _, .o_r0_w0_sb_sc => ("o", false, false, "sb-sc")
  | _, .o_r0_w0_sa_sa2 => ("o", false, false, "sa-sa2")
  | _, .o_r0_w0_sa_sb => ("o", false, false, "sa-sb")
  | _, .o_r0_w1_sb_sc => ("o", false, true, "sb-sc")
  | _, .o_r0_w1_sa_sa2 => ("o", false, true, "sa-sa2")
  | _, .o_r0_w1_sa_sb => ("o", false, true, "sa-sb")
  | _, .o_r1_w0_sb_sc => ("o", true, false, "sb-sc")
  | _, .o_r1_w0_sa_sa2 => ("o", true, false, "sa-sa2")
  | _, .o_r1_w0_sa_sb => ("o", true, false, "sa-sb")
  | _, .o_r1_w1_sb_sc => ("o", true, true, "sb-sc")
  | _, .o_r1_w1_sa_sa2 => ("o", true, true, "sa-sa2")
  | _, .o_r1_w1_sa_sb => ("o", true, true, "sa-sb")

/-- Source payload construction after the fixed BF0 namespace: two station
placeholders, two bit fields, and the role's fixed tail. -/
def StoreRole.body {odd : Bool} (r : StoreRole odd) : String :=
  let f := r.fields
  "north[north17[base,store[" ++ f.1 ++ "," ++ f.1 ++ ":k{0}," ++
    (if f.2.1 then "1" else "0") ++ "," ++
    (if f.2.2.1 then "1" else "0") ++ "," ++ f.1 ++ ":k{1}," ++ f.2.2.2 ++ "]]]"

/-- The namespace is fixed independently of every variable store field. -/
def StoreRole.text {odd : Bool} (r : StoreRole odd) : String :=
  "c43-r1-BF0:" ++ r.body

/-- A store template can only occupy its original role's class index. -/
inductive Template (odd : Bool) : Nat → Type where
  | nonStore {i : Nat} (arity : Nat) (keyMode : Bool) (head : Head) (body : String) :
      Template odd i
  | store (role : StoreRole odd) : Template odd role.classIndex

/-- Preserve arity, key mode and text as the existing public triple. -/
def Template.render {odd : Bool} : (i : Nat) → Template odd i → Nat × Bool × String
  | _, .nonStore ar km h body => (ar, km, "c43-r1-BF0" ++ h.text ++ body)
  | _, .store role => (2, false, role.text)

/-- Complete structural alternatives needed by the store-class proof. -/
def TemplateShape (odd : Bool) (i : Nat) (value : Nat × Bool × String) : Prop :=
  (∃ (ar : Nat) (km : Bool) (h : Head) (body : String),
    value = (ar, km, "c43-r1-BF0" ++ h.text ++ body)) ∨
  (∃ role : StoreRole odd, i = role.classIndex ∧ value = (2, false, role.text))

/-- The shape theorem is over constructors, independent of every array. -/
theorem Template.shape {odd : Bool} {i : Nat} (d : Template odd i) :
    TemplateShape odd i (Template.render i d) := by
  cases d with
  | nonStore ar km h body => exact Or.inl ⟨ar, km, h, body, rfl⟩
  | store role => exact Or.inr ⟨role, rfl, rfl⟩

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Positioned lookup preserves the actual class index as well as spelling. -/
theorem template_lookup_shape {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).get? i = some value) : TemplateShape odd i value := by
  simpa only [Nat.zero_add] using LocatedTree.lookup_property Template.render (TemplateShape odd)
    (fun _ d => d.shape) t h

/-- The public-array variant uses actual erasure, never an assumed equality
between a new descriptor and an old literal array. -/
theorem template_array_shape {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    TemplateShape odd i value := by
  simpa only [Nat.zero_add] using LocatedTree.array_lookup_property Template.render
      (TemplateShape odd)
    (fun _ d => d.shape) t h

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- The four namespace alternatives for route-private entries. -/
inductive Private where
  | nonStore (head : Head) (body : String)
  | fup (body : String)
  | lft (odd : Bool)

/-- The original two lift entry spellings. -/
def lftText (odd : Bool) : String :=
  let p := if odd then "o" else "e"
  "c43-r1-north[north17[base,lo[" ++ p ++ "," ++ p ++ ":kLFT1.H,3]]]"

/-- Source rendering with no raw-label alternative. -/
def Private.render : Private → String
  | .nonStore h body => "c43-r1-BF0" ++ h.text ++ body
  | .fup body => "c43-r1-FUP0:" ++ body
  | .lft odd => lftText odd

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor
