/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralDropSource

@[expose] public section


/-! Source shear success for the DROP7 components of Z10B. The renderer checks
crossing bonds before inserting seven vertical cells. This module starts with
the local geometric invariant; concrete source-word producers are separate. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralDrop
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)

/-- A consecutive source pair either stays adjacent after lifting, or crosses
by seven vertical cells with the original source bond on its two facing ports. -/
def EdgeOK (y : Int) (a b : TileAt) : Prop :=
  distance (lift y b.1) (lift y a.1) = 1 ∨
    ∃ g : String, a.2 (toward a.1 b.1) = some g ∧
      b.2 (toward b.1 a.1) = some g ∧
      ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7

/-- One valid source edge makes the checked shear step succeed. The newest
output cell has exactly the lifted position of the new source cell, including
a crossing that patches faces and inserts bridge cells. -/
theorem shearStep_success (y : Int) (old a b : TileAt) (rest : List TileAt)
    (ha : a.1 = lift y old.1) (h : EdgeOK y old b) :
    ∃ out : List TileAt, shearStep y (some old) (a :: rest) b = some out ∧
      ∃ head tail, out = head :: tail ∧ head.1 = lift y b.1 := by
  rcases h with h | ⟨g, hg, hb, hz⟩
  · simp only [shearStep, ha, h, ↓reduceIte]
    exact ⟨_, rfl, _, _, rfl, rfl⟩
  · by_cases hd : distance (lift y b.1) (lift y old.1) = 1
    · simp only [shearStep, ha, hd, ↓reduceIte]
      exact ⟨_, rfl, _, _, rfl, rfl⟩
    · simp only [shearStep, ha, hd, ↓reduceIte, hg, hb, ne_eq,
        not_true_eq_false, hz]
      exact ⟨_, rfl, _, _, rfl, rfl⟩

/-- Every consecutive source pair meets the checked crossing criterion. -/
def ChainOK (y : Int) : Option TileAt → List TileAt → Prop
  | _, [] => True
  | none, b :: bs => ChainOK y (some b) bs
  | some a, b :: bs => EdgeOK y a b ∧ ChainOK y (some b) bs

/-- The reverse accumulator ends at the lifted position of the last source
cell. Its patched faces are deliberately unrestricted. -/
def AccOK (y : Int) : Option TileAt → List TileAt → Prop
  | none, rev => rev = []
  | some old, rev => ∃ a rest, rev = a :: rest ∧ a.1 = lift y old.1

/-- Checked shear is total on a source chain satisfying the geometric and bond
invariant. Induction uses only consecutive edges, never enumerating stock. -/
theorem shearAux_success (y : Int) (tiles : List TileAt)
    (previous : Option TileAt) (rev : List TileAt)
    (ha : AccOK y previous rev) (hc : ChainOK y previous tiles) :
    ∃ out, shearAux y previous rev tiles = some out := by
  induction tiles generalizing previous rev with
  | nil => exact ⟨rev.reverse, rfl⟩
  | cons b bs ih =>
    cases previous with
    | none =>
      have hr : rev = [] := ha
      subst rev
      obtain ⟨out, hout⟩ := ih (some b) [(lift y b.1, b.2)]
        ⟨_, [], rfl, rfl⟩ hc
      exact ⟨out, by simpa only [shearAux, shearStep, Option.bind_some] using hout⟩
    | some old =>
      obtain ⟨a, rest, rfl, hp⟩ := ha
      obtain ⟨next, hs, head, tail, hn, hh⟩ := shearStep_success y old a b rest hp hc.1
      obtain ⟨out, hout⟩ := ih (some b) next ⟨head, tail, hn, hh⟩ hc.2
      exact ⟨out, by simpa only [shearAux, hs, Option.bind_some] using hout⟩

/-- Source chain validity suffices for the public shear renderer to return an
actual list, ruling out its failure branch before constructing any family. -/
theorem shear_success (y : Int) (tiles : List TileAt) (h : ChainOK y none tiles) :
    ∃ out, shear y tiles = some out :=
  shearAux_success y tiles none [] rfl h

#print axioms shearStep_success
#print axioms shearAux_success
#print axioms shear_success
end Tile.Section4.U4.Z10BStructuralDrop
