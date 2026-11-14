/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.Window
public import Mathlib.Data.Finset.Basic

@[expose] public section


/-!
# Halfspace windows with finite geometric overrides

The windows drawn in Figures 5 and 6 of Meunier et al. are infinite cuts with
only a finite detour near the prospective keystone.  This file records that
description as data.  The picture is not part of the semantics: a descriptor
denotes one total Boolean side predicate, and its complete boundary is still
derived by `Window.boundary`.

Overrides are stored relative to an anchor.  Translating the anchor therefore
translates the entire infinite window, including every boundary face, without
rechecking an infinite family of coordinates.
-/

namespace Tile
namespace Geometry
namespace Window

/-- A translation-covariant window obtained from an arbitrary predicate in
anchor-relative coordinates and finitely many relative cell flips.  This is
the common semantic core for straight halfspaces, corners, and the finite
detours drawn in window-movie arguments. -/
structure FiniteOverride (d : ℕ) where
  relativeBase : Position d → Bool
  anchor : Position d
  flips : Finset (Position d)
  complement : Bool := false

namespace FiniteOverride

/-- Build a finite override from a relative patch carrying its desired side
value.  Only cells where `desired` differs from the base are stored. -/
def ofRelativePatch {d : ℕ} (relativeBase : Position d → Bool)
    (anchor : Position d) (region : Finset (Position d))
    (desired : Position d → Bool) : FiniteOverride d where
  relativeBase := relativeBase
  anchor := anchor
  flips := region.filter fun p => desired p ≠ relativeBase p
  complement := false

/-- Evaluate the unmodified relative-coordinate predicate. -/
def base {d : ℕ} (descriptor : FiniteOverride d) (p : Position d) : Bool :=
  descriptor.relativeBase (p - descriptor.anchor)

/-- A cell belongs to the translated finite override region. -/
def IsOverride {d : ℕ} (descriptor : FiniteOverride d)
    (p : Position d) : Prop :=
  p - descriptor.anchor ∈ descriptor.flips

instance decidableIsOverride {d : ℕ} (descriptor : FiniteOverride d)
    (p : Position d) : Decidable (descriptor.IsOverride p) := by
  unfold IsOverride
  infer_instance

@[simp]
theorem ofRelativePatch_base {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    (p : Position d) :
    (ofRelativePatch relativeBase anchor region desired).base p =
      relativeBase (p - anchor) := rfl

@[simp]
theorem ofRelativePatch_isOverride_iff {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    (p : Position d) :
    (ofRelativePatch relativeBase anchor region desired).IsOverride p ↔
      p - anchor ∈ region ∧
        desired (p - anchor) ≠ relativeBase (p - anchor) := by
  simp [ofRelativePatch, IsOverride]

/-- Apply the finite flips before the optional global shore exchange. -/
def rawSide {d : ℕ} (descriptor : FiniteOverride d)
    (p : Position d) : Bool :=
  if descriptor.IsOverride p then !(descriptor.base p) else descriptor.base p

/-- The total Boolean window denoted by the descriptor. -/
def toWindow {d : ℕ} (descriptor : FiniteOverride d) : Window d :=
  fun p => if descriptor.complement then !(descriptor.rawSide p)
    else descriptor.rawSide p

/-- On the declared patch, the constructed window has exactly the desired
side value. -/
theorem ofRelativePatch_toWindow_of_mem {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    {p : Position d} (hp : p - anchor ∈ region) :
    (ofRelativePatch relativeBase anchor region desired).toWindow p =
      desired (p - anchor) := by
  cases hdesired : desired (p - anchor) <;>
    cases hbase : relativeBase (p - anchor) <;>
    simp [toWindow, rawSide, IsOverride, base, ofRelativePatch,
      hp, hdesired, hbase]

/-- Outside the patch, the constructed window is exactly its base. -/
theorem ofRelativePatch_toWindow_of_not_mem {d : ℕ}
    (relativeBase : Position d → Bool) (anchor : Position d)
    (region : Finset (Position d)) (desired : Position d → Bool)
    {p : Position d} (hp : p - anchor ∉ region) :
    (ofRelativePatch relativeBase anchor region desired).toWindow p =
      relativeBase (p - anchor) := by
  simp [toWindow, rawSide, IsOverride, base, ofRelativePatch, hp]

/-- Translate a descriptor solely by translating its anchor. -/
def translate {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) : FiniteOverride d where
  relativeBase := descriptor.relativeBase
  anchor := Position.translate v descriptor.anchor
  flips := descriptor.flips
  complement := descriptor.complement

@[simp]
theorem translate_relativeBase {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).relativeBase = descriptor.relativeBase := rfl

@[simp]
theorem translate_anchor {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).anchor =
      Position.translate v descriptor.anchor := rfl

@[simp]
theorem translate_flips {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).flips = descriptor.flips := rfl

@[simp]
theorem translate_complement {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).complement = descriptor.complement := rfl

@[simp]
theorem base_translate {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).base (Position.translate v p) =
      descriptor.base p := by
  simp [base, translate]

@[simp]
theorem isOverride_translate {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).IsOverride (Position.translate v p) ↔
      descriptor.IsOverride p := by
  simp [IsOverride, translate]

@[simp]
theorem rawSide_translate {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).rawSide (Position.translate v p) =
      descriptor.rawSide p := by
  simp [rawSide]

@[simp]
theorem toWindow_translate_apply {d : ℕ} (v p : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).toWindow (Position.translate v p) =
      descriptor.toWindow p := by
  simp [toWindow]

/-- Anchor translation is exactly generic window translation globally. -/
theorem toWindow_translate {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).toWindow = descriptor.toWindow.translate v := by
  funext p
  have hp : p = Position.translate v (Position.translate (-v) p) := by simp
  rw [hp, toWindow_translate_apply, Window.translate_apply]

@[simp]
theorem translate_zero {d : ℕ} (descriptor : FiniteOverride d) :
    descriptor.translate 0 = descriptor := by
  cases descriptor
  simp [translate, Position.translate]

theorem translate_translate {d : ℕ} (u v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).translate u = descriptor.translate (u + v) := by
  cases descriptor
  simp [translate, Position.translate_translate]

@[simp]
theorem toWindow_outside {d : ℕ} (descriptor : FiniteOverride d)
    {p : Position d} (hp : ¬descriptor.IsOverride p) :
    descriptor.toWindow p =
      if descriptor.complement then !(descriptor.base p) else descriptor.base p := by
  simp [toWindow, rawSide, hp]

@[simp]
theorem toWindow_inside {d : ℕ} (descriptor : FiniteOverride d)
    {p : Position d} (hp : descriptor.IsOverride p) :
    descriptor.toWindow p =
      if descriptor.complement then descriptor.base p else !(descriptor.base p) := by
  cases hcomplement : descriptor.complement <;>
    simp [toWindow, rawSide, hp, hcomplement]

/-- For a non-complemented descriptor, disagreement with the base is an
exact certificate that the cell is one of the stored finite flips. -/
theorem isOverride_of_toWindow_ne_base {d : ℕ}
    (descriptor : FiniteOverride d) {p : Position d}
    (hcomplement : descriptor.complement = false)
    (hne : descriptor.toWindow p ≠ descriptor.base p) :
    descriptor.IsOverride p := by
  by_contra houtside
  apply hne
  rw [descriptor.toWindow_outside houtside, hcomplement]
  rfl

private theorem complemented_ne_iff (complement first second : Bool) :
    (if complement then !first else first) ≠
        (if complement then !second else second) ↔ first ≠ second := by
  cases complement <;> cases first <;> cases second <;> decide

/-- Away from the two finite endpoint overrides, boundary membership is
exactly disagreement of the relative base predicate. -/
theorem mem_boundary_of_endpoints_outside {d : ℕ}
    (descriptor : FiniteOverride d) (face : Face d)
    (hcell : ¬descriptor.IsOverride face.cell)
    (hneighbor : ¬descriptor.IsOverride face.neighbor) :
    face ∈ descriptor.toWindow.boundary ↔
      descriptor.base face.cell ≠ descriptor.base face.neighbor := by
  rw [Window.mem_boundary]
  rw [descriptor.toWindow_outside hcell,
    descriptor.toWindow_outside hneighbor]
  exact complemented_ne_iff _ _ _

/-- Every derived boundary face either crosses the relative base boundary or
touches the finite override region.  Thus an arbitrary visual detour reduces
to one base classifier and two finite endpoint ledgers. -/
theorem boundary_localization {d : ℕ}
    (descriptor : FiniteOverride d) {face : Face d}
    (hboundary : face ∈ descriptor.toWindow.boundary) :
    descriptor.base face.cell ≠ descriptor.base face.neighbor ∨
      descriptor.IsOverride face.cell ∨
        descriptor.IsOverride face.neighbor := by
  by_cases hcell : descriptor.IsOverride face.cell
  · exact Or.inr (Or.inl hcell)
  · by_cases hneighbor : descriptor.IsOverride face.neighbor
    · exact Or.inr (Or.inr hneighbor)
    · exact Or.inl
        ((descriptor.mem_boundary_of_endpoints_outside face hcell hneighbor).mp
          hboundary)

/-- Exact set-level covariance of the complete derived boundary. -/
theorem boundary_translate {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).toWindow.boundary =
      Face.translate v '' descriptor.toWindow.boundary := by
  rw [toWindow_translate, Window.boundary_translate]

end FiniteOverride

/-- A coordinate halfspace whose side assignment is flipped at finitely many
relative lattice cells.  `complement` permits globally exchanging the two
shore names without changing the geometric boundary. -/
structure HalfspaceOverride (d : ℕ) where
  axis : Fin d
  cut : ℤ
  anchor : Position d
  flips : Finset (Position d)
  complement : Bool := false

namespace HalfspaceOverride

/-- The unmodified coordinate-halfspace side. -/
def base {d : ℕ} (descriptor : HalfspaceOverride d) (p : Position d) : Bool :=
  decide (descriptor.cut ≤ (p - descriptor.anchor) descriptor.axis)

/-- A cell belongs to the finite translated override region. -/
def IsOverride {d : ℕ} (descriptor : HalfspaceOverride d)
    (p : Position d) : Prop :=
  p - descriptor.anchor ∈ descriptor.flips

instance decidableIsOverride {d : ℕ} (descriptor : HalfspaceOverride d)
    (p : Position d) : Decidable (descriptor.IsOverride p) := by
  unfold IsOverride
  infer_instance

/-- The side before the optional global shore exchange. -/
def rawSide {d : ℕ} (descriptor : HalfspaceOverride d)
    (p : Position d) : Bool :=
  if descriptor.IsOverride p then !(descriptor.base p) else descriptor.base p

/-- The total window denoted by a finite descriptor. -/
def toWindow {d : ℕ} (descriptor : HalfspaceOverride d) : Window d :=
  fun p => if descriptor.complement then !(descriptor.rawSide p)
    else descriptor.rawSide p

/-- Translate a descriptor by moving its anchor.  The cut coordinate and
finite relative override set are deliberately unchanged. -/
def translate {d : ℕ} (v : Position d)
    (descriptor : HalfspaceOverride d) : HalfspaceOverride d where
  axis := descriptor.axis
  cut := descriptor.cut
  anchor := Position.translate v descriptor.anchor
  flips := descriptor.flips
  complement := descriptor.complement

@[simp]
theorem translate_axis {d : ℕ} (v : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).axis = descriptor.axis := rfl

@[simp]
theorem translate_cut {d : ℕ} (v : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).cut = descriptor.cut := rfl

@[simp]
theorem translate_flips {d : ℕ} (v : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).flips = descriptor.flips := rfl

@[simp]
theorem translate_complement {d : ℕ} (v : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).complement = descriptor.complement := rfl

@[simp]
theorem base_translate {d : ℕ} (v p : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).base (Position.translate v p) =
      descriptor.base p := by
  simp [base, translate]

@[simp]
theorem isOverride_translate {d : ℕ} (v p : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).IsOverride (Position.translate v p) ↔
      descriptor.IsOverride p := by
  simp [IsOverride, translate]

@[simp]
theorem rawSide_translate {d : ℕ} (v p : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).rawSide (Position.translate v p) =
      descriptor.rawSide p := by
  simp [rawSide]

@[simp]
theorem toWindow_translate_apply {d : ℕ} (v p : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).toWindow (Position.translate v p) =
      descriptor.toWindow p := by
  simp [toWindow]

/-- Translating the finite descriptor gives exactly the generic translated
total window, not merely agreement on occupied cells. -/
theorem toWindow_translate {d : ℕ} (v : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).toWindow = descriptor.toWindow.translate v := by
  funext p
  have hp : p = Position.translate v (Position.translate (-v) p) := by simp
  rw [hp, toWindow_translate_apply, Window.translate_apply]

@[simp]
theorem translate_zero {d : ℕ} (descriptor : HalfspaceOverride d) :
    descriptor.translate 0 = descriptor := by
  cases descriptor
  simp [translate, Position.translate]

theorem translate_translate {d : ℕ} (u v : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).translate u = descriptor.translate (u + v) := by
  cases descriptor
  simp [translate, Position.translate_translate]

@[simp]
theorem toWindow_outside {d : ℕ} (descriptor : HalfspaceOverride d)
    {p : Position d} (hp : ¬descriptor.IsOverride p) :
    descriptor.toWindow p =
      if descriptor.complement then !(descriptor.base p) else descriptor.base p := by
  simp [toWindow, rawSide, hp]

@[simp]
theorem toWindow_inside {d : ℕ} (descriptor : HalfspaceOverride d)
    {p : Position d} (hp : descriptor.IsOverride p) :
    descriptor.toWindow p =
      if descriptor.complement then descriptor.base p else !(descriptor.base p) := by
  cases hcomplement : descriptor.complement <;>
    simp [toWindow, rawSide, hp, hcomplement]

private theorem complemented_ne_iff (complement first second : Bool) :
    (if complement then !first else first) ≠
        (if complement then !second else second) ↔ first ≠ second := by
  cases complement <;> cases first <;> cases second <;> decide

/-- Away from the two finite endpoint override tests, boundary membership is
exactly boundary membership for the underlying coordinate halfspace. -/
theorem mem_boundary_of_endpoints_outside {d : ℕ}
    (descriptor : HalfspaceOverride d) (face : Face d)
    (hcell : ¬descriptor.IsOverride face.cell)
    (hneighbor : ¬descriptor.IsOverride face.neighbor) :
    face ∈ descriptor.toWindow.boundary ↔
      descriptor.base face.cell ≠ descriptor.base face.neighbor := by
  rw [Window.mem_boundary]
  rw [descriptor.toWindow_outside hcell,
    descriptor.toWindow_outside hneighbor]
  exact complemented_ne_iff _ _ _

/-- A step on a different coordinate axis cannot cross the underlying
halfspace. -/
theorem base_eq_neighbor_of_axis_ne {d : ℕ}
    (descriptor : HalfspaceOverride d) (face : Face d)
    (haxis : face.direction.axis ≠ descriptor.axis) :
    descriptor.base face.cell = descriptor.base face.neighbor := by
  have hcoordinate : face.neighbor descriptor.axis = face.cell descriptor.axis := by
    simp [Face.neighbor, Position.translate, Direction.step, haxis]
  have hrelative :
      (face.neighbor - descriptor.anchor) descriptor.axis =
        (face.cell - descriptor.anchor) descriptor.axis := by
    exact congrArg (fun value : ℤ => value - descriptor.anchor descriptor.axis)
      hcoordinate
  simp only [base]
  rw [hrelative]

/-- Every boundary face is either parallel to the chosen cut axis or touches
the finite override region.  This is the finite-obligation principle used to
replace an infinite drawn detour by a finite seam ledger. -/
theorem boundary_localization {d : ℕ}
    (descriptor : HalfspaceOverride d) {face : Face d}
    (hboundary : face ∈ descriptor.toWindow.boundary) :
    face.direction.axis = descriptor.axis ∨
      descriptor.IsOverride face.cell ∨
      descriptor.IsOverride face.neighbor := by
  by_cases haxis : face.direction.axis = descriptor.axis
  · exact Or.inl haxis
  · right
    by_cases hcell : descriptor.IsOverride face.cell
    · exact Or.inl hcell
    · right
      by_contra hneighbor
      have hbase := descriptor.base_eq_neighbor_of_axis_ne face haxis
      exact (descriptor.mem_boundary_of_endpoints_outside face hcell hneighbor).mp
        hboundary hbase

/-- Descriptor translation also gives exact set-level covariance of the
complete derived boundary. -/
theorem boundary_translate {d : ℕ} (v : Position d)
    (descriptor : HalfspaceOverride d) :
    (descriptor.translate v).toWindow.boundary =
      Face.translate v '' descriptor.toWindow.boundary := by
  rw [toWindow_translate, Window.boundary_translate]

end HalfspaceOverride
end Window
end Geometry
end Tile
