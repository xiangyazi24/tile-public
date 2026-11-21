/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Index

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Blocks
section

def mw17Signature_scaleInt_pos (scale : ℕ+) : Prop := 0 < scaleInt scale
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_scaleInt_ne_zero (scale : ℕ+) : Prop := scaleInt scale ≠ 0
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_ediv_add_one_eq_or_eq_add_one (scale : ℕ+) (x : ℤ) : Prop :=
    Int.ediv (x + 1) (scaleInt scale) = Int.ediv x (scaleInt scale) ∨
      Int.ediv (x + 1) (scaleInt scale) =
        Int.ediv x (scaleInt scale) + 1
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_ediv_sub_one_eq_or_eq_sub_one (scale : ℕ+) (x : ℤ) : Prop :=
    Int.ediv (x - 1) (scaleInt scale) = Int.ediv x (scaleInt scale) ∨
      Int.ediv (x - 1) (scaleInt scale) =
        Int.ediv x (scaleInt scale) - 1
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_emod_eq_pred_of_ediv_add_one_ne (scale : ℕ+) (x : ℤ)
    (h : Int.ediv (x + 1) (scaleInt scale) ≠ Int.ediv x (scaleInt scale)) : Prop :=
    Int.emod x (scaleInt scale) = scaleInt scale - 1
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_emod_eq_zero_of_ediv_sub_one_ne (scale : ℕ+) (x : ℤ)
    (h : Int.ediv (x - 1) (scaleInt scale) ≠ Int.ediv x (scaleInt scale)) : Prop :=
    Int.emod x (scaleInt scale) = 0
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_eq_or_adjacent_of_adjacent {d : ℕ} (scale : ℕ+)
    {p q : Geometry.Position d} (hadjacent : Geometry.Adjacent p q) : Prop :=
    blockIndex scale p = blockIndex scale q ∨
      Geometry.Adjacent (blockIndex scale p) (blockIndex scale q)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offsetInt_eq_of_blockIndex_translate_ne {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (e : Geometry.Direction d)
    (h : blockIndex scale (Geometry.Position.translate e.step p)
      ≠ blockIndex scale p) : Prop :=
    offsetInt scale p e.axis =
      match e.sign with
      | Geometry.AxisSign.positive => scaleInt scale - 1
      | Geometry.AxisSign.negative => 0
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offsetInt_nonneg {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) : Prop :=
    0 ≤ offsetInt scale p i
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offsetInt_lt {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) : Prop :=
    offsetInt scale p i < scaleInt scale
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offset_coe {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) : Prop :=
    (((offset scale p i : Fin scale) : ℕ) : ℤ) = offsetInt scale p i
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_cellOf_address {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) : Prop :=
    cellOf scale (blockIndex scale p) (offset scale p) = p
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_coordinate_bounds_of_blockIndex_eq {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) (q : ℤ)
    (hindex : blockIndex scale p i = q) : Prop :=
    scaleInt scale * q ≤ p i ∧
      p i < scaleInt scale * (q + 1)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_ediv_emod_cell (scale : ℕ+) (q : ℤ) (r : Fin scale) : Prop :=
    Int.ediv (scaleInt scale * q + ((r : ℕ) : ℤ)) (scaleInt scale) = q ∧
      Int.emod (scaleInt scale * q + ((r : ℕ) : ℤ))
        (scaleInt scale) = ((r : ℕ) : ℤ)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) : Prop :=
    blockIndex scale (cellOf scale q r) = q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offset_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) : Prop :=
    offset scale (cellOf scale q r) = r
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_address_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) : Prop :=
    address scale (cellOf scale q r) = (q, r)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_scaleVector_neg {d : ℕ} (scale : ℕ+)
    (k : Geometry.Position d) : Prop :=
    scaleVector scale (-k) = -scaleVector scale k
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_translate_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) : Prop :=
    blockIndex scale (Geometry.Position.translate (scaleVector scale k) p) =
      Geometry.Position.translate k (blockIndex scale p)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_translate_neg_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) : Prop :=
    blockIndex scale
        (Geometry.Position.translate (-scaleVector scale k) p) =
      Geometry.Position.translate (-k) (blockIndex scale p)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offset_translate_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) : Prop :=
    offset scale (Geometry.Position.translate (scaleVector scale k) p) =
      offset scale p
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_cellOf_injective {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) : Prop :=
    Function.Injective (cellOf scale q)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_mem_cells_iff {d : ℕ} (scale : ℕ+)
    (q p : Geometry.Position d) : Prop :=
    p ∈ cells scale q ↔ blockIndex scale p = q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_card_cells {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) : Prop :=
    (cells scale q).card = (scale : ℕ) ^ d
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_existsUnique_mem_cells {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) : Prop :=
    ∃! q, p ∈ cells scale q
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_cells_disjoint {d : ℕ} (scale : ℕ+)
    {q r : Geometry.Position d} (hne : q ≠ r) : Prop :=
    Disjoint (cells scale q) (cells scale r)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_ediv_add_eq_self (scale : ℕ+) (x c : ℤ)
    (hlow : 0 ≤ Int.emod x (scaleInt scale) + c)
    (hhigh : Int.emod x (scaleInt scale) + c < scaleInt scale) : Prop :=
    Int.ediv (x + c) (scaleInt scale) = Int.ediv x (scaleInt scale)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_ediv_add_eq_succ (scale : ℕ+) (x c : ℤ)
    (hlow : scaleInt scale ≤ Int.emod x (scaleInt scale) + c)
    (hhigh : Int.emod x (scaleInt scale) + c < 2 * scaleInt scale) : Prop :=
    Int.ediv (x + c) (scaleInt scale) = Int.ediv x (scaleInt scale) + 1
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_ediv_add_eq_pred (scale : ℕ+) (x c : ℤ)
    (hlow : -scaleInt scale ≤ Int.emod x (scaleInt scale) + c)
    (hhigh : Int.emod x (scaleInt scale) + c < 0) : Prop :=
    Int.ediv (x + c) (scaleInt scale) = Int.ediv x (scaleInt scale) - 1
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_offsetInt_apply {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (i : Fin d) : Prop :=
    offsetInt scale p i = Int.emod (p i) (scaleInt scale)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_translate_step_apply_axis {d : ℕ} (e : Geometry.Direction d)
    (p : Geometry.Position d) : Prop :=
    Geometry.Position.translate e.step p e.axis =
      p e.axis + e.sign.coefficient
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_translate_step_apply_of_ne {d : ℕ} (e : Geometry.Direction d)
    (p : Geometry.Position d) {i : Fin d} (hi : i ≠ e.axis) : Prop :=
    Geometry.Position.translate e.step p i = p i
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_translate_step_of_interior {d : ℕ} (scale : ℕ+)
    {p : Geometry.Position d} {e : Geometry.Direction d}
    (hinterior : InteriorStep scale p e) : Prop :=
    blockIndex scale (Geometry.Position.translate e.step p) =
      blockIndex scale p
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_translate_step_of_not_interior {d : ℕ} (scale : ℕ+)
    {p : Geometry.Position d} {e : Geometry.Direction d}
    (hcross : ¬ InteriorStep scale p e) : Prop :=
    blockIndex scale (Geometry.Position.translate e.step p) =
      Geometry.Position.translate e.step (blockIndex scale p)
end
end Tile.Blocks

namespace Tile.Blocks
section

def mw17Signature_blockIndex_translate_step_eq_iff {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (e : Geometry.Direction d) : Prop :=
    blockIndex scale (Geometry.Position.translate e.step p) =
        blockIndex scale p ↔ InteriorStep scale p e
end
end Tile.Blocks

