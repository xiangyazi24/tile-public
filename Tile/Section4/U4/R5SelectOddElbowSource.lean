/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5SelectOddElbowSemantic

@[expose] public section


/-!
# All-face source provenance for the actual odd SELECT elbow

The first-store rewrite is inverted as a source Slot, rather than only on
its downward face. Every unchanged slot keeps its actual original row;
the other alternatives are the three constructors at the actual first
matching store triple. No semantic role is invented for an arbitrary
numeric Kind, and no orientation conclusion is assumed.
-/
set_option autoImplicit false

namespace Tile.Section4.U4.R5SelectOddElbowSource

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverSelect
open R5SelectStructuralDecoder R5SelectOddElbowSemantic

attribute [local irreducible] Data.stock Data.rows

def saSlot (a : Slot) : Slot := (a.1, CBPElbow.saKind a.2.1, a.2.2)
def elbowSlot (a b : Slot) : Slot :=
  (a.1 + pos 0 0 1, CBPElbow.elbowKind a.2.1 b.2.1, b.2.2)
def sbSlot (b c : Slot) : Slot := (c.1, CBPElbow.sbKind b.2.1 c.2.1, c.2.2)

/-- A generic inversion of the first matching triple. The skipped prefix
is structural evidence; the suffix and queried slot stay arbitrary. -/
theorem elbow_slot_of_skips {n : Nat} {slots : List Slot}
    (hskip : SkipsStore n slots) (a b c : Slot) (rest : List Slot)
    (hmatch : CBPElbow.storeMatch a b c = true) :
    ∀ (_ : slots.drop n = a :: b :: c :: rest)
      (x : Slot) (_ : x ∈ CBPElbow.elbowSlots slots),
      x ∈ slots ∨ x = saSlot a ∨ x = elbowSlot a b ∨ x = sbSlot b c := by
  induction hskip with
  | zero slots =>
      intro hdrop x hx
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [CBPElbow.elbowSlots, if_pos hmatch] at hx
      change x ∈ saSlot a :: elbowSlot a b :: sbSlot b c :: rest at hx
      simp only [List.mem_cons] at hx
      rcases hx with hsa | helbow | hsb | hrest
      · exact Or.inr (Or.inl hsa)
      · exact Or.inr (Or.inr (Or.inl helbow))
      · exact Or.inr (Or.inr (Or.inr hsb))
      · exact Or.inl (List.mem_cons_of_mem a
          (List.mem_cons_of_mem b (List.mem_cons_of_mem c hrest)))
  | step p q u tail n noMatch skips ih =>
      intro hdrop x hx
      rw [CBPElbow.elbowSlots, noMatch] at hx
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with hhead | hx
      · exact Or.inl (List.mem_cons.mpr (Or.inl hhead))
      · have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
          simpa only [List.drop_succ_cons] using hdrop
        rcases ih hdrop' x hx with hold | hnew
        · exact Or.inl (List.mem_cons_of_mem p hold)
        · exact Or.inr hnew

/-- Every actual post-elbow slot has an actual first-store boundary and is
an original slot or one of precisely its three rewritten source slots. -/
theorem odd_slot_origin (k : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ CBPElbow.elbowSlots ((FamilySelect.oddData k).slots read write)) :
    ∃ a b c : Slot, ∃ rest : List Slot,
      ((FamilySelect.oddData k).slots read write).drop 8 = a :: b :: c :: rest ∧
      CBPElbow.storeMatch a b c = true ∧
      (x ∈ (FamilySelect.oddData k).slots read write ∨
        x = saSlot a ∨ x = elbowSlot a b ∨ x = sbSlot b c) := by
  obtain ⟨a, b, c, rest, hdrop, hmatch, _⟩ := odd_first_store_source k read write
  exact ⟨a, b, c, rest, hdrop, hmatch,
    elbow_slot_of_skips (odd_source_skips_first_store k read write)
      a b c rest hmatch hdrop x hx⟩

/-- All-face stock inversion with the complete numeric source tile kept.
The extras alternative is explicit; it is not an orientation assumption. -/
theorem odd_stock_face_source (k : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).elbow.stock)
    (e : Direction 3) (l : Label) (hface : v e = some l) :
    v ∈ (FamilySelect.oddData k).extras ∨
      ∃ r ∈ (FamilySelect.oddData k).rows,
        ∃ x ∈ CBPElbow.elbowSlots ((FamilySelect.oddData k).slots r.b r.bp),
          v = (FamilySelect.oddData k).tile x.2.1 r ∧
          ∃ selectors : List Sel,
            x.2.1.face e = some (l.1, selectors) ∧
            l.2 = selectors.map (evalSel (FamilySelect.oddData k).keyOf r) := by
  rcases (((FamilySelect.oddData k).elbow).mem_stock v).mp hv with
    ⟨r, hr, x, hx, heq⟩ | hextra
  · right
    rw [CBPElbow.rows_elbow] at hr
    refine ⟨r, hr, x, hx, heq, ?_⟩
    rw [heq] at hface
    change (x.2.1.face e).map
      (fun f => (f.1, f.2.map (evalSel (FamilySelect.oddData k).keyOf r))) =
        some l at hface
    obtain ⟨⟨c, selectors⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hface
    exact ⟨selectors, hs, rfl⟩
  · exact Or.inl hextra

end Tile.Section4.U4.R5SelectOddElbowSource

#print axioms Tile.Section4.U4.R5SelectOddElbowSource.odd_slot_origin
#print axioms Tile.Section4.U4.R5SelectOddElbowSource.odd_stock_face_source
