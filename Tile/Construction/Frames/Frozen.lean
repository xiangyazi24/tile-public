/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Frames

@[expose] public section


/-!
Frame images of a String-valued family whose source labels are in frame zero.
For untagged source labels this is the `fam.py` rotation and suffix rule.
Every frame is constructed directly from the original family.  Appending a
suffix is not a group action on already-framed Strings.
-/

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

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
  fun d => (t ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm d)).map (label j)

@[simp] theorem tile_apply (j : Fin 4) (t : PhysicalTile 3 String)
    (d : Direction 3) :
    tile j t d =
      (t ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm d)).map (label j) := rfl

theorem tile_injective (j : Fin 4) : Function.Injective (tile j) := by
  intro s t h
  funext d
  have hd := congrFun h ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)) d)
  simp only [tile, Equiv.symm_apply_apply] at hd
  exact Option.map_injective (label_injective j) hd

/-- The `j`-th physical family, always imaged directly from the original F0. -/
def family (j : Fin 4) (F : Tile.Construction.Family.Family String) :
    Tile.Construction.Family.Family String :=
  F.map (tile j)

theorem stock_family (j : Fin 4) (F : Tile.Construction.Family.Family String) :
    (family j F).stock = F.stock.image (tile j) :=
  Tile.Construction.Family.Family.stock_map _ _

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

@[simp] theorem tile_zero (t : PhysicalTile 3 String) :
    tile (0 : Fin 4) t = t := by
  have hlabel : label (0 : Fin 4) = id := by
    funext s
    exact label_zero s
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [tile, hlabel, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Family.FrameAction.dirPerm,
      QuarterTurn.inverse, QuarterTurn.rotateDirection,
      QuarterTurn.rotateAxis, QuarterTurn.rotateSign]

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

@[simp] theorem stock_family_zero (F : Tile.Construction.Family.Family String) :
    (family (0 : Fin 4) F).stock = F.stock := by
  rw [stock_family]
  have h : tile (0 : Fin 4) = id := by
    funext t
    exact tile_zero t
  rw [h, Finset.image_id]

#print axioms label_injective
#print axioms tile_injective
#print axioms stock_family_zero

end Tile.Construction.Frames.Frozen
