/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.OddElbowSource
public import Tile.Construction.Family.SelectKeyedRoute
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# Same-direction provenance for every actual odd SELECT elbow face

The first rewritten triple has two moved store labels. Every other nonblank
face has an original same-direction witness evaluated at the same actual
row. This does not identify the original witness with the installed tile.

The generic proof inducts only on SkipsStore and checks the six direction
constructors of the three rewrite kinds. Source specialization projects
the actual first triple after drop 8; the remaining suffix is opaque.
Store spellings use descriptor_store_text and four direct tree lookups.
No build, evaluator, stock scan or path-index enumeration was run.
-/
set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowFaces

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select
open Tile.Checker.CBPDescriptor
open Tile.Construction.Select.Decoder Tile.Construction.Select.OddElbowSemantic

attribute [local irreducible] Data.stock Data.rows

/-- SA preserves its other directions and moves only its west label. -/
theorem sa_face_source (a : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.saKind a).face e = some f) :
    a.face e = some f ∨ a.fxm = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.saKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- Every nonblank elbow face uses one of the two supplied store labels. -/
theorem elbow_face_source (a b : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.elbowKind a b).face e = some f) :
    a.fxm = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.elbowKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- SB preserves its other directions and receives the second moved label. -/
theorem sb_face_source (b c : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.sbKind b c).face e = some f) :
    c.face e = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.sbKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- An arbitrary direction of the first rewrite is old in that direction,
or is one of the two store labels of the actual matching triple. -/
theorem elbow_face_of_skips {n : Nat} {slots : List Slot}
    (hskip : SkipsStore n slots) (a b c : Slot) (rest : List Slot)
    (hmatch : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true) :
    ∀ (_ : slots.drop n = a :: b :: c :: rest)
      (x : Slot) (_ : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots)
      (e : Direction 3) (f : Nat × List Sel), x.2.1.face e = some f →
        (∃ y ∈ slots, y.2.1.face e = some f) ∨
          a.2.1.fxm = some f ∨ b.2.1.fzp = some f := by
  induction hskip with
  | zero slots =>
      intro hdrop x hx e f hf
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hmatch] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · rcases sa_face_source a.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inl rfl), hold⟩
        · exact Or.inr (Or.inl hnew)
      · exact Or.inr (elbow_face_source a.2.1 b.2.1 e f hf)
      · rcases sb_face_source b.2.1 c.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨c, List.mem_cons_of_mem a
            (List.mem_cons_of_mem b (List.mem_cons.mpr (Or.inl rfl))), hold⟩
        · exact Or.inr (Or.inr hnew)
      · exact Or.inl ⟨x, List.mem_cons_of_mem a
          (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)), hf⟩
  | step p q u tail n noMatch skips ih =>
      intro hdrop x hx e f hf
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, noMatch] at hx
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with hhead | hx
      · exact Or.inl ⟨x, List.mem_cons.mpr (Or.inl hhead), hf⟩
      · have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
          simpa only [List.drop_succ_cons] using hdrop
        rcases ih hdrop' x hx e f hf with ⟨y, hy, hfy⟩ | hnew
        · exact Or.inl ⟨y, List.mem_cons_of_mem p hy, hfy⟩
        · exact Or.inr hnew

/-- The source names the second bond SA-to-SB, with both row bits retained. -/
def secondStoreRole : Bool → Bool → StoreRole true
  | false, false => .o_r0_w0_sa_sb
  | false, true => .o_r0_w1_sa_sb
  | true, false => .o_r1_w0_sa_sb
  | true, true => .o_r1_w1_sa_sb

/-- Both exceptional labels belong to the very same actual first triple.
This projects precisely the accepted first-store boundary, not its tail. -/
theorem odd_first_store_sources (k : Fin 4) (read write : Bool) :
    ∃ a b c : Slot, ∃ rest : List Slot,
      ((Tile.Construction.Family.Select.oddData k).slots read write).drop 8 = a :: b :: c :: rest ∧
      Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true ∧
      a.2.1.fxm = some ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∧
      b.2.1.fzp = some ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  fin_cases k <;> cases read <;> cases write
  all_goals exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩

/-- Same-direction source provenance specialized to the actual odd slots. -/
theorem odd_elbow_face_source (k : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
        ((Tile.Construction.Family.Select.oddData k).slots read write))
    (e : Direction 3) (f : Nat × List Sel) (hf : x.2.1.face e = some f) :
    (∃ y ∈ (Tile.Construction.Family.Select.oddData k).slots read write, y.2.1.face e = some f) ∨
      f = ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∨
      f = ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  obtain ⟨a, b, c, rest, hdrop, hmatch, hfirst, hsecond⟩ :=
    odd_first_store_sources k read write
  rcases elbow_face_of_skips (odd_source_skips_first_store k read write)
      a b c rest hmatch hdrop x hx e f hf with hold | hnew | hnew
  · exact Or.inl hold
  · exact Or.inr (Or.inl (Option.some.inj (hnew.symm.trans hfirst)))
  · exact Or.inr (Or.inr (Option.some.inj (hnew.symm.trans hsecond)))

private theorem string_toString (s : String) : toString s = s := rfl

end Tile.Construction.Select.OddElbowFaces

#print axioms Tile.Construction.Select.OddElbowFaces.elbow_face_of_skips
#print axioms Tile.Construction.Select.OddElbowFaces.odd_first_store_sources
