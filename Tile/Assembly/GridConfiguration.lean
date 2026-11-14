/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Assembly.Configuration
public import Tile.Geometry.Window

@[expose] public section


/-!
# Integer-grid configuration operations

This module specializes generic partial configurations to the translation
action and Boolean shores of the integer lattice.  It contains no glue or
growth semantics, so the same decomposition laws apply to any payload placed
on this grid.
-/

namespace Tile
namespace Configuration

/-- Translate a grid configuration by precomposition with subtraction. -/
def translate {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    Configuration (Geometry.Position d) α :=
  fun p => c (p - v)

/-- Retain exactly the cells on one Boolean shore. -/
def onSide {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d)
    (side : Bool) : Configuration (Geometry.Position d) α :=
  fun p => if w p = side then c p else none

@[simp]
theorem translate_apply {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) (p : Geometry.Position d) :
    c.translate v (Geometry.Position.translate v p) = c p := by
  simp [translate, Geometry.Position.translate]

theorem onSide_isSubconfiguration {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d)
    (side : Bool) : IsSubconfiguration (c.onSide w side) c := by
  intro p x hx
  unfold onSide at hx
  split at hx
  · exact hx
  · simp at hx

/-- Opposite shores cannot make competing occupied claims. -/
theorem onSide_compatible {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d) :
    Compatible (c.onSide w false) (c.onSide w true) := by
  intro p x y hx hy
  cases hside : w p <;> simp [onSide, hside] at hx hy

/-- Restricting to both shores and joining reconstructs the original
configuration exactly. -/
theorem join_onSides {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d) :
    join (c.onSide w false) (c.onSide w true) (onSide_compatible c w) = c := by
  funext p
  cases hside : w p <;> cases hvalue : c p <;>
    simp [join, onSide, hside, hvalue]

/-- Translation commutes with restricting a configuration to a translated
shore. -/
theorem translate_onSide {d : ℕ} {α : Type*}
    (v : Geometry.Position d) (c : Configuration (Geometry.Position d) α)
    (w : Geometry.Window d) (side : Bool) :
    (c.onSide w side).translate v =
      (c.translate v).onSide (w.translate v) side := by
  rfl

/-- Translating a one-cell placement translates exactly its target cell. -/
theorem translate_place {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α)
    (p : Geometry.Position d) (value : α) :
    (c.place p value).translate v =
      (c.translate v).place (Geometry.Position.translate v p) value := by
  funext q
  by_cases hq : q = Geometry.Position.translate v p
  · subst q
    rw [translate_apply]
    simp
  · have hpreimage : q - v ≠ p := by
      intro h
      apply hq
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply] at hi
      simp only [Geometry.Position.translate_apply]
      omega
    simp [translate, place, hq, hpreimage]

end Configuration
end Tile
