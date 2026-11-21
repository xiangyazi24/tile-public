/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Data

@[expose] public section

/-!
# Chain templates: coordinate boxes and turning points, read off the corners

The cells of every chain template are the polyline through its turning points
(`Tile.Construction.Chain.Chain.cellsK_poly`).  Two facts about a polyline need only its corners:

* a property of cells that is closed under taking a cell between two cells (a box, for
  instance) holds on the whole polyline once it holds on the corners (`polyline_closed`);
* every corner of a polyline whose consecutive corners are axis-aligned is one of its cells
  (`corner_mem_polyline`).

So each chain template lies in the box `[chainLo k, chainHi k]` spanned by its turning points
(`chainTmpl_box`), and each turning point is a template cell (`turn_mem_cellsK`); no template
cell is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)
open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline
  polyline_cons_cons)

/-! ## Properties closed under betweenness -/

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

/-- **A polyline lies in every region that contains its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) : ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q :=
  polyline_closed _ (fun a b q ha hb hq => by
    unfold InReg at ha hb ⊢
    unfold InBox at hq
    omega) xs h

/-! ## Corners of aligned polylines -/

/-- Two corners are aligned when at least two coordinates agree. -/
def Aligned (a b : Pt) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1) ∨ (a.1 = b.1 ∧ a.2.2 = b.2.2) ∨ (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2)

/-- Consecutive corners of a corner list are aligned. -/
def AllAligned : List Pt → Prop
  | a :: b :: rest => Aligned a b ∧ AllAligned (b :: rest)
  | _ => True

private theorem indexed_last (f : ℕ → Pt) (n : ℕ) :
    (f 0 :: (List.range n).map (fun i => f (i + 1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i + 1)) = (List.range (n + 1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

private theorem step_endpoint (a b : ℤ) :
    a + (if 0 < b - a then 1 else -1) * ((b - a).natAbs : ℤ) = b := by
  by_cases hp : 0 < b - a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    omega

/-- An axis segment between aligned corners ends at the second corner. -/
theorem segment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * (i : ℤ), a.2.1, a.2.2))
      (b.1 - a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * (i : ℤ), a.2.2))
        (b.2.1 - a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1, a.2.1, a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * (i : ℤ)))
        (b.2.2 - a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

/-- **Every corner of an aligned corner list is a cell of its polyline.** -/
theorem corner_mem_polyline : ∀ xs : List Pt, AllAligned xs → ∀ c ∈ xs, c ∈ polyline xs
  | [], _, c, hc => by simp at hc
  | [a], _, c, hc => by
    change c ∈ [a]
    exact hc
  | a :: b :: rest, h, c, hc => by
    obtain ⟨hab, hr⟩ := h
    have hb : b ∈ a :: axisSegment a b := List.mem_of_getLast? (segment_last a b hab)
    have hpl : polyline (b :: rest) = b :: (polyline (b :: rest)).drop 1 := by
      cases rest <;> rfl
    rw [polyline_cons_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_append_left _ List.mem_cons_self
    · have ih := corner_mem_polyline (b :: rest) hr c hc
      rw [hpl] at ih
      rcases List.mem_cons.mp ih with rfl | ih
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ ih

/-! ## The chain templates -/

/-- Consecutive turning points of every chain template are aligned. -/
theorem chainTurns_aligned (k : CKind) : AllAligned (chainTurns k) := by
  cases k <;> simp [chainTurns, AllAligned, Aligned]

/-- **A turning point of a chain template is a template cell.** -/
theorem turn_mem_cellsK {k : CKind} {x : Pt} (h : x ∈ chainTurns k) : x ∈ cellsK k := by
  rw [cellsK_poly]
  exact corner_mem_polyline _ (chainTurns_aligned k) x h

/-- The low corner of the box of each chain template (minimum over its turning points). -/
def chainLo : CKind → Pt
  | .P => (-1, 2, 0)
  | .F => (-1, 8, -1)
  | .M => (-1, 8, -1)
  | .HE => (-35, 8, -2)
  | .Q => (-32, 18, -2)
  | .TC => (-2, 2, -17)
  | .W => (-2, 18, -17)
  | .HS => (-3, 17, -16)
  | .X => (-1, 18, -13)

/-- The high corner of the box of each chain template (maximum over its turning points). -/
def chainHi : CKind → Pt
  | .P => (0, 8, 5)
  | .F => (32, 18, 9)
  | .M => (31, 19, 9)
  | .HE => (0, 25, 11)
  | .Q => (0, 19, -1)
  | .TC => (33, 20, -1)
  | .W => (31, 19, -14)
  | .HS => (-1, 18, -14)
  | .X => (-1, 18, -13)

/-- The cell `c` lies in the box of the chain template `k`. -/
def InChainBox (k : CKind) (c : Pt) : Prop :=
  (chainLo k).1 ≤ c.1 ∧ c.1 ≤ (chainHi k).1 ∧
    (chainLo k).2.1 ≤ c.2.1 ∧ c.2.1 ≤ (chainHi k).2.1 ∧
    (chainLo k).2.2 ≤ c.2.2 ∧ c.2.2 ≤ (chainHi k).2.2

theorem inChainBox_between (k : CKind) (a b q : Pt) (ha : InChainBox k a)
    (hb : InChainBox k b) (hq : InBox a b q) : InChainBox k q := by
  unfold InChainBox at ha hb ⊢
  unfold InBox at hq
  omega

/-- Every turning point of a chain template lies in its box. -/
theorem chainTurns_box (k : CKind) : ∀ c ∈ chainTurns k, InChainBox k c := by
  cases k <;> simp [chainTurns, InChainBox, chainLo, chainHi]

/-- **Every cell of a chain template lies in its box.** -/
theorem chainTmpl_box (k : CKind) : ∀ e ∈ chainTmpl k, InChainBox k (Entry.cell e) := by
  intro e he
  have hc : Entry.cell e ∈ polyline (chainTurns k) := by
    rw [← cellsK_poly]
    exact List.mem_map_of_mem he
  exact polyline_closed (InChainBox k) (inChainBox_between k) _ (chainTurns_box k) _ hc

end Tile.Construction.Chain.TemplateBoxes

#print axioms Tile.Construction.Chain.TemplateBoxes.polyline_closed
#print axioms Tile.Construction.Chain.TemplateBoxes.corner_mem_polyline
#print axioms Tile.Construction.Chain.TemplateBoxes.turn_mem_cellsK
#print axioms Tile.Construction.Chain.TemplateBoxes.chainTmpl_box
