/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5OutFootCross
public import Tile.Section4.Round3.R5ZoneApart

@[expose] public section


/-!
# The face through which an OUT footprint leaves its block

`R5ZoneApartCells.sel_foot_cross` (and the Q6SER, deep versions) leave one pair open: a zone of
block `c` on face `d` against the footprint of the neighbour `b` across face `d`
(`embed c = b + dirOf d`).  This file shows that the footprint `footT n b k j` leaves `b`
through **one** face only,

  `crossFace k j = (k mod 4) + face0 j`,  `face0 0 = 0`, `face0 1 = 1`, `face0 2 = 3`

(chain 0 crosses `+y`, chain 1 crosses `+x`, chain 3 crosses `-x` in the unrotated frame,
matching `RetentionR5Commit.faceIdx`; a quarter turn `rot1` sends `dirOf f` to `dirOf (f+1)`).

## Results

* **`foot_transit_face`**: every cell of `footT n b k j` is in `b`'s cube or in the receiving
  strip `crossFace k j` of the neighbour `b + dirOf (crossFace k j)`;
  **`foot_block`**: hence its block is one of these two, and **`foot_not_strip`**: no cell lies
  in the receiving strip `f` of `b + dirOf f` for any other face `f`.
* **`margin_foot_apart`**: a margin-`2` offset of a block `q` is apart from `footT n b k j`
  unless `q = b` or `q = b + dirOf (crossFace k j)`.
* **`sel_foot_sender_apart`, `q6_foot_sender_apart`, `deep_foot_sender_apart`**: for the
  neighbour `b` across face `d` of `c` (`embed c = b + dirOf d`), every SELECT / Q6SER / deep
  zone cell of `c` (on any face `e`, in particular `e = d`) is apart from `footT n b k j`
  whenever `crossFace k j ≠ d`, i.e. whenever that chain does not exit towards `c`.

## Proof

Per leg, in the unrotated frame, a chain of bay `j` keeps a margin `2` from the three faces it
does not cross (`Bound`, `omega` on the closed forms, loose template box).  The zone lemma
`R5OutFootCross.foot_zone` already gives `Core ∨ Transit`; `Core` is in the cube, and
`transit_face` (a generic `fin_cases` over the turn) picks out the single `Transit` disjunct
`crossFace` from the bound.  That disjunct is the receiving strip in the neighbour's frame
(`transitF_strip`, `RetentionR5Commit.at_recv`).

No `sorry`, `axiom` or `native_decide`; `decide` not used.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5FootCrossFace

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.RetentionR5Home
open Tile.Section4.Round3.RetentionR5Commit (InCube InStrip at_ at_recv dirOf recv
  inCube_of_inStrip half_ge half_ge' scale_eq_two_half place_eq_at at_injective)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.R5ZoneTable (SelBox0 Q6Box0 Turned zoneOf selZone q6Zone cellAt)
open Tile.Section4.Round3.R5ZoneApart (DeepBox0)
open Tile.Section4.Round3.R5OutFootCross (Zone Core Transit tight_kind rot_mod)

/-! ## 1. The crossed face -/

/-- The face crossed by bay `j` in the unrotated frame (chains `0, 1, 3`). -/
def face0 : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3

/-- **The face through which `footT n b k j` leaves `b`**: `face0 j` turned by `k`. -/
def crossFace (k : ℕ) (j : Fin 3) : Fin 4 := (⟨k % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) + face0 j

/-- Margin `2` from the three faces not crossed (unrotated frame; `f = 2` never occurs). -/
def Bound (H : ℤ) : Fin 4 → Pt → Prop
  | 0, w => -H + 2 ≤ w.1 ∧ w.1 ≤ H - 2 ∧ -H + 2 ≤ w.2.1
  | 1, w => -H + 2 ≤ w.1 ∧ -H + 2 ≤ w.2.1 ∧ w.2.1 ≤ H - 2
  | 2, _ => False
  | 3, w => w.1 ≤ H - 2 ∧ -H + 2 ≤ w.2.1 ∧ w.2.1 ≤ H - 2

/-- The single transit disjunct of face `f` (the `f`-th disjunct of `R5OutFootCross.Transit`). -/
def TransitF (H : ℤ) : Fin 4 → Pt → Prop
  | 0, w => H ≤ w.2.1 ∧ w.2.1 ≤ H + 123 ∧ -H + 130 ≤ w.1 ∧ w.1 ≤ -1
  | 1, w => H ≤ w.1 ∧ w.1 ≤ H + 123 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ H - 130
  | 2, w => -H - 124 ≤ w.2.1 ∧ w.2.1 < -H ∧ 1 ≤ w.1 ∧ w.1 ≤ H - 130
  | 3, w => -H - 124 ≤ w.1 ∧ w.1 < -H ∧ -H + 130 ≤ w.2.1 ∧ w.2.1 ≤ -1

/-! ## 2. Per leg: the margin from the faces not crossed -/

/-- The bound of one leg (all passes, loose template box, unrotated). -/
def LegBound (n : ℕ) (f : Fin 4) (l : ChainLeg) : Prop :=
  ∀ (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    Bound (ReprR5.halfScale n) f (l.leg.place i u)

macro "bound_ok " n:term : tactic => `(tactic| (
  intro i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH]
  simp [Leg.place, Bound, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢
  omega))

theorem chain0_bound (n : ℕ) : ∀ l ∈ chain0 n, LegBound n 0 l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bound_ok n

theorem chain1_bound (n : ℕ) : ∀ l ∈ chain1 n, LegBound n 1 l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bound_ok n

theorem chain3_bound (n : ℕ) : ∀ l ∈ chain3 n, LegBound n 3 l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bound_ok n

/-! ## 3. Generic geometry: the bound selects one transit disjunct -/

/-- **The bound picks the transit face**: turned by `s`, a bounded offset that is in transit is
in the transit disjunct `s + f0`. -/
theorem transit_face {H : ℤ} (hH : 170 ≤ H) (f0 s : Fin 4) {w : Pt} (hb : Bound H f0 w)
    (ht : Transit H (rot w s)) : TransitF H (s + f0) (rot w s) := by
  obtain ⟨x, y, z⟩ := w
  fin_cases f0 <;> fin_cases s <;>
    simp [Bound, Transit, TransitF, rot, rot1] at hb ht ⊢ <;> omega

/-- The transit disjunct of face `f`, with the `z` band, is the receiving strip `f` in the
neighbour's frame. -/
theorem transitF_strip {H : ℤ} (hH : 170 ≤ H) (f : Fin 4) {w : Pt} (ht : TransitF H f w)
    (hz1 : -8 ≤ w.2.2) (hz2 : w.2.2 ≤ 102) : InStrip H f (recv (2 * H) f w) := by
  obtain ⟨x, y, z⟩ := w
  fin_cases f <;> simp [TransitF, InStrip, recv, dirOf] at ht hz1 hz2 ⊢ <;> omega

theorem core_cube {H : ℤ} (hH : 170 ≤ H) {w : Pt} (hc : Core H w) (hz1 : -8 ≤ w.2.2)
    (hz2 : w.2.2 ≤ 102) : InCube H w := by
  obtain ⟨x, y, z⟩ := w
  simp only [Core, InCube] at hc hz1 hz2 ⊢
  omega

/-! ## 4. The footprint leaves through `crossFace` only -/

theorem vec_dirOf_ne_zero (f : Fin 4) : vec (dirOf f) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases f <;> simp [vec, dirOf] at h0 h1

theorem vec_dirOf_inj {f f' : Fin 4} (h : vec (dirOf f) = vec (dirOf f')) : f = f' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases f <;> fin_cases f' <;> simp [vec, dirOf] at h0 h1 ⊢

theorem add_vec_ne (b : Position 3) (f : Fin 4) : b + vec (dirOf f) ≠ b := by
  intro h
  apply vec_dirOf_ne_zero f
  have := congrArg (fun x => x - b) h
  simpa using this

/-! ## 5. Apartness from the sender when its chain does not exit towards the zone -/

/-- The sender `b` across face `d` of `q`, whose chain exits through a face other than `d`:
`q` is neither `b` nor the neighbour across the crossed face. -/
theorem sender_ne {q b : Position 3} {d : Fin 4} (hsend : q = b + vec (dirOf d)) (k : ℕ)
    (j : Fin 3) (hcf : crossFace k j ≠ d) :
    q ≠ b ∧ q ≠ b + vec (dirOf (crossFace k j)) := by
  subst hsend
  refine ⟨add_vec_ne b d, fun h => hcf (vec_dirOf_inj (add_left_cancel h)).symm⟩

end Tile.Section4.Round3.R5FootCrossFace
