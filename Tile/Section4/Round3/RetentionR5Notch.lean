/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.RetentionR5Commit

@[expose] public section


/-!
# The R5 notch: only the last TDN pass reaches receiver depth 113

the source analysis left a notch: receiver depths 113 to 123 (124 on the east face), where the
incoming transit strip (`RetentionR5Commit.InStrip`) meets the receiver core
(depth at least 113, `H − a = 113`).  This file shows, affinely, for every `n`,
every side and every site, with box templates, what reaches the notch.  A crossing
cell outside its sender at receiver depth at least 113 is a cell of the **final TDN
pass** of chain 0, 1 or 3 (`TDN_12`: pass 11, 8 or 2 of the leg).  Its depth is
exactly `97 + u.y`, so its template row is `u.y ≥ 16`.

The notch census (`.tilecc/rebuild/tables/design-round5/a6/notch_census.py`, real
`lift.lift_pass` tiles, `n = 0..3`, both parities, 3 and 5 stations) gives the same
answer.  Its notch cells are exactly the `TDN_12` template rows `u.y = 16..25`, at
depths 113 to 122.  They form the same station-local set for every `n` in each
parity, and their number is linear in the station count.  They are station bodies
(`R1`, `R1_DST`, `R1_NORTH17`), the keyed reset route (`R1_RESET_FIRST/MIDDLE`) and
the sheared head path (`R1_RESET_HEAD`).  In particular they include the source analysis §3's
witnesses `(−1, j, −8)` for `18 ≤ j ≤ 25` and `(−3, j, 4)` for `16 ≤ j ≤ 24`,
confirmed cell for cell against the generator for `n = 0..3`.  So a lemma "the notch
holds only the gate/reader pair" is false, even for exact templates.  Every notch
transit cell, the `TDN_12` gate included, is a write of the sender's own
post-commit job: alternative A of `TransitServedAfterCommit`.  Only the receiver's
reader above the gate, which is not a transit write, needs alternative B or C.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.RetentionR5Notch

open Tile.Geometry Tile.Blocks
open Tile.Section4.Round3.RetentionR5Home Tile.Section4.Round3.RetentionR5Commit
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)

/-- Receiver depth: distance from the entered face, in the receiving block's
centred frame (face `f` is entered from the sender side `−dirOf f`).  The TDN_12
gate is at depth 115 on every face. -/
def depthOf (H : ℤ) : Fin 4 → Pt → ℤ
  | 0, w => w.2.1 + H
  | 1, w => w.1 + H
  | 2, w => H - w.2.1
  | 3, w => H - w.1

/-- **Only TDN_12 reaches the notch** (affine, pass index explicit, every `n`, all
four sides, box templates).  A crossing cell outside its sender at receiver depth
at least 113 is a cell of the last TDN pass of chain 0, 1 or 3, at depth
`97 + u.y`, so `u.y ≥ 16`. -/
theorem notch_is_tdn12 (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (ReprR5.halfScale n) (rot ((leg n s).place i u) side))
    (hd : 113 ≤ depthOf (ReprR5.halfScale n) (face side s)
      (recv (ScaleR5.scaleR5 n) (face side s) (rot ((leg n s).place i u) side))) :
    ((s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)) ∧
      depthOf (ReprR5.halfScale n) (face side s)
        (recv (ScaleR5.scaleR5 n) (face side s) (rot ((leg n s).place i u) side)) =
          97 + u.2.1 ∧
      16 ≤ u.2.1 := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout hd ⊢
  rw [hc] at hd ⊢
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, depthOf, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      ScaleR5.px] at hlo hhi hout hd ⊢ <;>
    omega

/-- **The notch, for transit cells**: every witness of a transit cell at receiver
depth at least 113 is a `TDN_12` cell with template row `u.y ≥ 16`. -/
theorem transit_notch_is_tdn12 {n : ℕ} {tpl : PassTemplates n} {b p : Position 3}
    (h : r5Transit n tpl b p) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Pt), u ∈ tpl.cells s i ∧
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      p = place n b side ((leg n s).place i u) ∧
      (113 ≤ depthOf (ReprR5.halfScale n) (face side s)
          (recv (ScaleR5.scaleR5 n) (face side s) (rot ((leg n s).place i u) side)) →
        ((s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)) ∧
          16 ≤ u.2.1) := by
  obtain ⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩ := h
  have hout : ¬ InCube (ReprR5.halfScale n) (rot ((leg n s).place i u) side) := by
    intro hin
    exact hne (by rw [place_eq_at]; exact blockIndex_at n b hin)
  refine ⟨side, s, i, u, hu, hlo, hhi, rfl, fun hd => ?_⟩
  obtain ⟨hs, -, hy⟩ := notch_is_tdn12 n side s i u hlo hhi (tpl.box s i u hu) hout hd
  exact ⟨hs, hy⟩

#print axioms notch_is_tdn12
#print axioms transit_notch_is_tdn12

end Tile.Section4.Round3.RetentionR5Notch
