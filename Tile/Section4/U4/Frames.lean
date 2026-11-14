/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Inventory
public import Tile.Section4.Round3.RotationEquivariance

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
  frame `k` turns by `ρ^k` (`RotationEquivariance.QT.rhoPow`, the turn carrying `F₀` to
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

namespace Tile.Section4.U4

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Mapping an option along an equivalence, read backwards. -/
theorem Option.map_equiv_eq_iff {α β : Type} (σ : α ≃ β) (o : Option α) (p : Option β) :
    o.map σ = p ↔ o = p.map σ.symm := by
  cases o <;> cases p <;> simp [Equiv.apply_eq_iff_eq_symm_apply]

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

theorem rotateTile_injective (A : FrameAction Label) (k : Fin 4) :
    Function.Injective (A.rotateTile k) := by
  intro s t h
  funext d
  have hd := congrFun h ((A.rotDir k) d)
  simp only [rotateTile_apply, Equiv.symm_apply_apply] at hd
  exact Option.map_injective (A.rotLabel k).injective hd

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
  rotDir k := dirPerm (Tile.Section4.Round3.QT.rhoPow k.val)
  rotLabel k := tagAdd Label₀ k

@[simp] theorem standard_rotDir_symm_apply (Label₀ : Type) (k : Fin 4) (d : Direction 3) :
    ((standard Label₀).rotDir k).symm d =
      (Tile.Section4.Round3.QT.rhoPow k.val).inverse.rotateDirection d := rfl

@[simp] theorem standard_rotLabel (Label₀ : Type) (k : Fin 4) :
    (standard Label₀).rotLabel k = tagAdd Label₀ k := rfl

/-- The standard rotation is the design's turn followed by the tag addition. -/
theorem standard_rotateTile (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 (Label₀ × Fin 4)) :
    (standard Label₀).rotateTile k t =
      GlueLift.liftTile (tagAdd Label₀ k)
        (Tile.ATAM.rotateTile (Tile.Section4.Round3.QT.rhoPow k.val) t) := by
  funext d; rfl

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Section4.Round3.QT.rhoPow k.val) t) := by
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

/-- **The four frames of a family.** -/
def frames (A : FrameAction Label) (F : Family Label) : Family Label :=
  F.product (Fin 4) A.rotateTile

theorem stock_frames (A : FrameAction Label) (F : Family Label) :
    (F.frames A).stock = Finset.univ.biUnion fun k => F.stock.image (A.rotateTile k) :=
  stock_product _ _ _

/-- **The face law of the four frames**: the fibre of the rotated family at `(e, p)` is
the union over the frames `k` of the rotated frame-0 fibres at the pulled-back face
`(rotDir k)⁻¹ e` and label `(rotLabel k)⁻¹ p`. -/
theorem fibre_frames (A : FrameAction Label) (F : Family Label) (e : Direction 3)
    (p : GluePort Label) :
    (F.frames A).fibre e p = Finset.univ.biUnion fun k =>
      (F.fibre ((A.rotDir k).symm e) (p.map (A.rotLabel k).symm)).image (A.rotateTile k) := by
  ext t
  simp only [mem_fibre, stock_frames, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨k, s, hs, rfl⟩, he⟩
    refine ⟨k, s, ⟨hs, ?_⟩, rfl⟩
    rw [FrameAction.rotateTile_apply] at he
    exact (Option.map_equiv_eq_iff _ _ _).1 he
  · rintro ⟨k, s, ⟨hs, he⟩, rfl⟩
    refine ⟨⟨k, s, hs, rfl⟩, ?_⟩
    rw [FrameAction.rotateTile_apply]
    exact (Option.map_equiv_eq_iff _ _ _).2 he

/-- **One frame**: the family turned into frame `k` alone (a family that the recipe stores
in a single rotated frame, such as `CBP d` in frame `(−d) mod 4`). -/
def frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) : Family Label :=
  F.map (A.rotateTile k)

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

/-- The fibre of one frame: the rotated fibre at the pulled-back face and label. -/
theorem fibre_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) (e : Direction 3)
    (p : GluePort Label) :
    (F.frame A k).fibre e p =
      (F.fibre ((A.rotDir k).symm e) (p.map (A.rotLabel k).symm)).image (A.rotateTile k) := by
  ext t
  simp only [mem_fibre, stock_frame, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, he⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    rw [FrameAction.rotateTile_apply] at he
    exact (Option.map_equiv_eq_iff _ _ _).1 he
  · rintro ⟨s, ⟨hs, he⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rw [FrameAction.rotateTile_apply]
    exact (Option.map_equiv_eq_iff _ _ _).2 he

/-! ### The frame law of a frame-0 leaf under the standard action -/

/-- The side-`k` tile of a frame-0 tile: turned by `ρ^k`, every label tagged `k`. -/
def sideTile (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    PhysicalTile 3 (Label₀ × Fin 4) :=
  GlueLift.liftTile (fun l => (l, k)) (Tile.ATAM.rotateTile (Tile.Section4.Round3.QT.rhoPow k.val) t)

/-- The rotation of a frame-0 tile is the side tile, as a function. -/
theorem standard_rotateTile_comp_tag0 (Label₀ : Type) (k : Fin 4) :
    (FrameAction.standard Label₀).rotateTile k ∘ GlueLift.liftTile (FrameAction.tag0 Label₀) =
      sideTile Label₀ k := by
  funext s; exact FrameAction.standard_rotateTile_tag0 Label₀ k s

/-- **The stock of the four frames of a leaf**: the union of its four side images. -/
theorem stock_frames_tag0 {Label₀ : Type} [DecidableEq Label₀] (F : Family Label₀) :
    ((F.lift (FrameAction.tag0 Label₀)).frames (FrameAction.standard Label₀)).stock =
      Finset.univ.biUnion fun k => F.stock.image (sideTile Label₀ k) := by
  rw [stock_frames]
  refine Finset.biUnion_congr rfl fun k _ => ?_
  rw [stock_lift, Finset.image_image, standard_rotateTile_comp_tag0]

/-- **The frame law of a leaf**: the fibre of the four frames of a frame-0 leaf `F` at a
tag-`k` label is the side-`k` image of the leaf fibre at the pulled-back face; the
other three frames contribute nothing, their tags differ. -/
theorem fibre_frames_tag0 {Label₀ : Type} [DecidableEq Label₀] (F : Family Label₀)
    (e : Direction 3) (l : Label₀) (k : Fin 4) :
    ((F.lift (FrameAction.tag0 Label₀)).frames (FrameAction.standard Label₀)).fibre e
        (some (l, k)) =
      (F.fibre ((Tile.Section4.Round3.QT.rhoPow k.val).inverse.rotateDirection e) (some l)).image
        (sideTile Label₀ k) := by
  have hsub : ∀ j : Fin 4, j - j = 0 := by decide
  have hne : ∀ j k : Fin 4, j ≠ k → k - j ≠ 0 := by decide
  rw [fibre_frames]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hjk : j = k
    · subst hjk
      have hp : (some (l, j) : GluePort (Label₀ × Fin 4)).map
          ((FrameAction.standard Label₀).rotLabel j).symm = (some l).map (FrameAction.tag0 Label₀) := by
        simp [FrameAction.tagAdd, FrameAction.tag0, hsub]
      rw [hp, fibre_lift _ (fun a b h => by simpa [FrameAction.tag0] using h),
        Finset.image_image, standard_rotateTile_comp_tag0] at hj
      exact hj
    · exfalso
      have hp : (some (l, k) : GluePort (Label₀ × Fin 4)).map
          ((FrameAction.standard Label₀).rotLabel j).symm = some (l, k - j) := by
        simp [FrameAction.tagAdd]
      rw [hp, fibre_lift_eq_empty] at hj
      · simp at hj
      · rintro (_ | l') h
        · cases h
        · have h' : (l', (0 : Fin 4)) = (l, k - j) := Option.some.inj h
          exact hne j k hjk (congrArg Prod.snd h').symm
  · intro ht
    refine ⟨k, ?_⟩
    have hp : (some (l, k) : GluePort (Label₀ × Fin 4)).map
        ((FrameAction.standard Label₀).rotLabel k).symm = (some l).map (FrameAction.tag0 Label₀) := by
      simp [FrameAction.tagAdd, FrameAction.tag0, hsub]
    rw [hp, fibre_lift _ (fun a b h => by simpa [FrameAction.tag0] using h), Finset.image_image,
      standard_rotateTile_comp_tag0]
    exact ht

/-- The stock of one frame of a frame-0 leaf: its side-`k` image. -/
theorem stock_frame_tag0 {Label₀ : Type} [DecidableEq Label₀] (F : Family Label₀) (k : Fin 4) :
    ((F.lift (FrameAction.tag0 Label₀)).frame (FrameAction.standard Label₀) k).stock =
      F.stock.image (sideTile Label₀ k) := by
  rw [stock_frame, stock_lift, Finset.image_image, standard_rotateTile_comp_tag0]

/-- **The frame law of one frame of a leaf**: at a tag-`k` label the fibre is the side-`k`
image of the leaf fibre at the pulled-back face. -/
theorem fibre_frame_tag0 {Label₀ : Type} [DecidableEq Label₀] (F : Family Label₀)
    (k : Fin 4) (e : Direction 3) (l : Label₀) :
    ((F.lift (FrameAction.tag0 Label₀)).frame (FrameAction.standard Label₀) k).fibre e
        (some (l, k)) =
      (F.fibre ((Tile.Section4.Round3.QT.rhoPow k.val).inverse.rotateDirection e) (some l)).image
        (sideTile Label₀ k) := by
  have hsub : ∀ j : Fin 4, j - j = 0 := by decide
  rw [fibre_frame]
  have hp : (some (l, k) : GluePort (Label₀ × Fin 4)).map
      ((FrameAction.standard Label₀).rotLabel k).symm = (some l).map (FrameAction.tag0 Label₀) := by
    simp [FrameAction.tagAdd, FrameAction.tag0, hsub]
  rw [hp, fibre_lift _ (fun a b h => by simpa [FrameAction.tag0] using h), Finset.image_image,
    standard_rotateTile_comp_tag0]
  rfl

/-- At a label of another tag the fibre of one frame is empty. -/
theorem fibre_frame_tag0_ne {Label₀ : Type} [DecidableEq Label₀] (F : Family Label₀)
    (k : Fin 4) (e : Direction 3) (l : Label₀) (j : Fin 4) (hjk : j ≠ k) :
    ((F.lift (FrameAction.tag0 Label₀)).frame (FrameAction.standard Label₀) k).fibre e
        (some (l, j)) = ∅ := by
  have hne : ∀ j k : Fin 4, j ≠ k → j - k ≠ 0 := by decide
  rw [fibre_frame]
  have hp : (some (l, j) : GluePort (Label₀ × Fin 4)).map
      ((FrameAction.standard Label₀).rotLabel k).symm = some (l, j - k) := by
    simp [FrameAction.tagAdd]
  rw [hp, fibre_lift_eq_empty]
  · simp
  · rintro (_ | l') h
    · cases h
    · have h' : (l', (0 : Fin 4)) = (l, j - k) := Option.some.inj h
      exact hne j k hjk (congrArg Prod.snd h').symm

end Family

end Tile.Section4.U4

#print axioms Tile.Section4.U4.Family.fibre_frames
#print axioms Tile.Section4.U4.FrameAction.standard_rotateTile_tag0
#print axioms Tile.Section4.U4.Family.fibre_frames_tag0
#print axioms Tile.Section4.U4.Family.fibre_frame_tag0
#print axioms Tile.Section4.U4.Family.fibre_frame_tag0_ne
