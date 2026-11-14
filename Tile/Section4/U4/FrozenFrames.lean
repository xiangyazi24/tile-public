/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Frames

@[expose] public section


/-!
Frame images of a String-valued family whose source labels are in frame zero.
For untagged source labels this is the `fam.py` rotation and suffix rule.
Every frame is constructed directly from the original family.  Appending a
suffix is not a group action on already-framed Strings.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FrozenFrames

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.Round3

def suffix (j : Fin 4) : String :=
  if j.val = 0 then "" else "@F" ++ toString j.val

def label (j : Fin 4) (s : String) : String := s ++ suffix j

@[simp] theorem label_zero (s : String) : label (0 : Fin 4) s = s := by
  simp [label, suffix]

theorem label_injective (j : Fin 4) : Function.Injective (label j) := by
  intro a b h
  exact (String.append_left_inj (suffix j)).mp (by simpa [label] using h)

/-- Source-frame-0 face rotation and fixed-frame String suffixing. -/
def tile (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => (t ((FrameAction.dirPerm (QT.rhoPow j.val)).symm d)).map (label j)

@[simp] theorem tile_apply (j : Fin 4) (t : PhysicalTile 3 String)
    (d : Direction 3) :
    tile j t d =
      (t ((FrameAction.dirPerm (QT.rhoPow j.val)).symm d)).map (label j) := rfl

theorem tile_injective (j : Fin 4) : Function.Injective (tile j) := by
  intro s t h
  funext d
  have hd := congrFun h ((FrameAction.dirPerm (QT.rhoPow j.val)) d)
  simp only [tile, Equiv.symm_apply_apply] at hd
  exact Option.map_injective (label_injective j) hd

/-- The `j`-th physical family, always imaged directly from the original F0. -/
def family (j : Fin 4) (F : Family String) : Family String :=
  F.map (tile j)

theorem stock_family (j : Fin 4) (F : Family String) :
    (family j F).stock = F.stock.image (tile j) :=
  Family.stock_map _ _

theorem stock_card (j : Fin 4) (F : Family String) :
    (family j F).stock.card = F.stock.card := by
  rw [stock_family, Finset.card_image_of_injective _ (tile_injective j)]

theorem mem_stock_image {j : Fin 4} {F : Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

theorem tile_mem_stock_iff (j : Fin 4) (F : Family String)
    (s : PhysicalTile 3 String) :
    tile j s ∈ (family j F).stock ↔ s ∈ F.stock := by
  rw [stock_family]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, hEq⟩
    exact (tile_injective j hEq).symm ▸ hu
  · intro hs
    exact ⟨s, hs, rfl⟩

theorem fibre_family (j : Fin 4) (F : Family String)
    (e : Direction 3) (p : GluePort String) :
    (family j F).fibre e (p.map (label j)) =
      (F.fibre ((FrameAction.dirPerm (QT.rhoPow j.val)).symm e) p).image (tile j) := by
  ext t
  simp only [Family.mem_fibre, stock_family, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, he⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    rw [tile_apply] at he
    exact Option.map_injective (label_injective j) he
  · rintro ⟨s, ⟨hs, he⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rw [tile_apply, he]

@[simp] theorem tile_zero (t : PhysicalTile 3 String) :
    tile (0 : Fin 4) t = t := by
  have hlabel : label (0 : Fin 4) = id := by
    funext s
    exact label_zero s
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [tile, hlabel, QT.rhoPow, FrameAction.dirPerm,
      QuarterTurn.inverse, QuarterTurn.rotateDirection,
      QuarterTurn.rotateAxis, QuarterTurn.rotateSign]

@[simp] theorem family_gen_zero (F : Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Family.map]

@[simp] theorem stock_family_zero (F : Family String) :
    (family (0 : Fin 4) F).stock = F.stock := by
  rw [stock_family]
  have h : tile (0 : Fin 4) = id := by
    funext t
    exact tile_zero t
  rw [h, Finset.image_id]

#print axioms label_injective
#print axioms tile_injective
#print axioms stock_card
#print axioms tile_mem_stock_iff
#print axioms fibre_family
#print axioms stock_family_zero

end Tile.Section4.U4.FrozenFrames
