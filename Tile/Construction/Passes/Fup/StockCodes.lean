/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.RouteShiftBase
import all Tile.Construction.Passes.Fup.PieceGenerated

@[expose] public section

/-!
# FUP stock face codes and receiver buckets

The stock as face codes (`fcode`), the receivers of a face as the increasing bucket of its code
(`stockR_fcode`, `mem_bucket`, `bucket_inc`), and the list facts used on buckets (`eq_of_mem_iff`,
`bucket_shift`).  Split from the former `PassDriverFupRowShift` so the generator census
(`Tile.Construction.Passes.Fup.StockG`) reads no relabelling data.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fup.PieceGenerated

/-! ## Increasing lists -/

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

/-! ## The stock as face codes -/

/-- The face code of stock row `s` in direction `e` (`0` for a blank face or past the end). -/
def fcode (s : ℕ) (e : Direction 3) : ℕ := faceCode (inventoryTileAt s e)

theorem stockR_fcode (s : ℕ) (d : Direction 3) :
    stockR s d = if fcode s d = 0 then #[] else
      indexBucket (directionRows d.opposite) (fcode s d) := by
  unfold stockR receiverIndices fcode
  rcases h : inventoryTileAt s d with _ | l <;> simp [faceCode]

/-- The bucket law of the computed receiver buckets (`Tile.Construction.Passes.Fup.Stock.mem_directionRows`). -/
theorem mem_bucket (e : Direction 3) (u s : ℕ) :
    s ∈ (indexBucket (directionRows e) u).toList ↔ s < stockCount ∧ fcode s e = u := by
  rw [Array.mem_toList_iff]
  exact mem_directionRows e u s

/-- Every computed receiver bucket is increasing (`Tile.Construction.Passes.Fup.Stock.directionRows_sorted`). -/
theorem bucket_inc (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList.Pairwise (· < ·) :=
  directionRows_sorted e u

end Tile.Construction.Passes.Fup.RouteShift
