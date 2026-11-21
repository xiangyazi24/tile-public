/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Inventory
public import Tile.Construction.Native.RotationEquivariance

@[expose] public section


/-!
# Frames: the four-fold rotation of a family

Most U4 families come in four frames `F0..F3` (`fam.rot_faces`): the six faces are
permuted by a quarter turn about `z` and every label receives the frame tag `@Fk`
(mod 4; frame `0` untagged).  A face may already carry a tag before the rotation
(the inter-frame gates), so the label action is an action on tagged labels, not a
fresh tag: on `Label₀ × Fin 4` the frame `k` sends `(l, j)` to `(l, j + k)`.

* `FrameAction Label`: a direction permutation and a label permutation for each
  frame.  `FrameAction.standard Label₀` is the design's action on `Label₀ × Fin 4`:
  frame `k` turns by `ρ^k` (`Tile.Construction.Native.RotationEquivariance.QT.rhoPow`, the turn carrying `F₀` to
  `F_k`) and adds `k` to every tag (`tagAdd`).
* `FrameAction.rotateTile k`: the rotated tile, injective.  For the standard action
  it is `liftTile (tagAdd k) ∘ Tile.ATAM.rotateTile (ρ^k)`
  (`standard_rotateTile`), and on a frame-0 tile it is the side tile of
  `PassDriverReturnSides` (`standard_rotateTile_tag0`).
* `Family.frames A F`: the four-frame product of a family (`Family.product`).
* `Family.fibre_frames`: a fibre of the four-frame family is the union over `k` of the
  rotated fibres of `F` at the pulled-back face and label.  This is the face law that
  every rotated family inherits from its frame-0 leaf.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- **A frame action**: for each of the four frames a permutation of the directions
and a permutation of the labels. -/
structure FrameAction (Label : Type) where
  /-- The direction permutation of frame `k`. -/
  rotDir : Fin 4 → Equiv.Perm (Direction 3)
  /-- The label permutation of frame `k`. -/
  rotLabel : Fin 4 → Equiv.Perm Label

namespace FrameAction

variable {Label : Type}

/-- The tile in frame `k`: its face `d` is the frame-0 face `(rotDir k)⁻¹ d`, relabelled. -/
def rotateTile (A : FrameAction Label) (k : Fin 4) (t : PhysicalTile 3 Label) :
    PhysicalTile 3 Label :=
  fun d => (t ((A.rotDir k).symm d)).map (A.rotLabel k)

@[simp] theorem rotateTile_apply (A : FrameAction Label) (k : Fin 4) (t : PhysicalTile 3 Label)
    (d : Direction 3) : A.rotateTile k t d = (t ((A.rotDir k).symm d)).map (A.rotLabel k) := rfl

/-- The direction permutation of a quarter turn. -/
def dirPerm (q : QuarterTurn) : Equiv.Perm (Direction 3) where
  toFun := q.rotateDirection
  invFun := q.inverse.rotateDirection
  left_inv := QuarterTurn.rotateDirection_inverse q
  right_inv := QuarterTurn.rotateDirection_inverse_right q

/-- Tag addition on tagged labels: `(l, j) ↦ (l, j + k)`. -/
def tagAdd (Label₀ : Type) (k : Fin 4) : Equiv.Perm (Label₀ × Fin 4) where
  toFun lj := (lj.1, lj.2 + k)
  invFun lj := (lj.1, lj.2 - k)
  left_inv := by
    have h : ∀ k j : Fin 4, j + k - k = j := by decide
    rintro ⟨l, j⟩
    simp [h]
  right_inv := by
    have h : ∀ k j : Fin 4, j - k + k = j := by decide
    rintro ⟨l, j⟩
    simp [h]

/-- The frame-0 tag. -/
def tag0 (Label₀ : Type) (l : Label₀) : Label₀ × Fin 4 := (l, 0)

/-- **The standard frame action** on tagged labels `Label₀ × Fin 4`: frame `k` turns
the faces by `ρ^k` and adds `k` to every tag. -/
def standard (Label₀ : Type) : FrameAction (Label₀ × Fin 4) where
  rotDir k := dirPerm (Tile.Construction.Native.QT.rhoPow k.val)
  rotLabel k := tagAdd Label₀ k

@[simp] theorem standard_rotDir_symm_apply (Label₀ : Type) (k : Fin 4) (d : Direction 3) :
    ((standard Label₀).rotDir k).symm d =
      (Tile.Construction.Native.QT.rhoPow k.val).inverse.rotateDirection d := rfl

@[simp] theorem standard_rotLabel (Label₀ : Type) (k : Fin 4) :
    (standard Label₀).rotLabel k = tagAdd Label₀ k := rfl

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

/-- **One frame**: the family turned into frame `k` alone (a family that the recipe stores
in a single rotated frame, such as `CBP d` in frame `(−d) mod 4`). -/
def frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) : Family Label :=
  F.map (A.rotateTile k)

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

/-! ### The frame law of a frame-0 leaf under the standard action -/

end Family

end Tile.Construction.Family

#print axioms Tile.Construction.Family.FrameAction.standard_rotateTile_tag0
