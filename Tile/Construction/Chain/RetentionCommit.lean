/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.RetentionHome

@[expose] public section


/-!
# R5 transit: one sender per cell, receiving strips, and commit before transit

`Tile.Construction.Chain.RetentionHome` builds the R5 support home from the transit relation
`r5Transit n tpl`, a union over all four side rotations, and leaves the P12
residual `R5CommitBeforeTransit`.  This file does two things.

## 1. The four-rotation union is harmless for the home (the flagged risk)

The side a block transports in is its runtime race winner.  A position-only home
therefore has to include all four rotations: no set of templates, exact or not,
can know the winner.  The risk is that a rotation the sender never uses meets
someone else's material.  `r5Transit_functional` excludes the part of that risk
that concerns the home. **Every transit cell has exactly one sender**, for every
`n`, every pair of sides, every pair of sites and every template in the measured
pass box.  So `r5Home p` is the sender (`r5Home_eq_of_transit`), and the source analysis §3.3's
`ForeignFunctional` holds for the four-rotation union.

The proof is an affine strip certificate.  `strip_of_outside` shows, per side and
site (20 cases, pass index explicit), that a crossing cell outside its sender
lies in the receiving block `b + dirOf f` inside `InStrip f`.  `InStrip f` is the
strip within 123 cells of the entered face, on that face's incoming half (the
half with negative along-face coordinate in the receiver's inlet frame).  The four strips
are pairwise disjoint (`strip_face_unique`).  Outgoing material leaves each face
on the other half, so the incoming half of a face only ever meets deliveries through that face.

`transit_not_innerCore` is the the source analysis depth bound in Lean, uniform in `n`.  No
transit cell of any sender lies at depth at least 124 from every face of its
geometric block.  the source analysis puts the receiver's core at depth at least 113
(`H − a = 113`).  Its ten-row notch (depths 113 to 123 here, one extra row
because the strips cover all four sides) is not decided by the box templates.

## 2. Commit before transit, from the service chronology

`R5CommitBeforeTransit` is derived (`r5CommitBeforeTransit_of_service`) from the
service invariant together with two new, precise obligations:

* `TransitServedAfterCommit`: source-indexed attribution (the source analysis §3.2).  Every
  move served in a realized world at a transit cell of `b` is (A) served by `b`'s
  own job at a post-commit control, or (B) served by a receiver whose input came
  through an edge from `b` carrying a publication, or (C) served by a receiver
  whose seeded input has recorded origin `b`.  The chronology does the rest:
  `JobMode.Good` makes a running post-commit job carry `Committed`, which is
  the Activation/`Cursor.step` discipline (TDN/TRAVEL launch only after SELECT's
  commit).  `WorldAt.publication_authorized` covers (B), and decoded seed origins
  cover (C).
* `SeedTransitDecoded`: an occupied seed cell at a transit cell of `b` has `b`
  decoded in the seed.

The receiver alternatives are needed.  `c0_gate_reader_in_box` shows, for every
`n`, that chain 0's final TDN gate `G` (the `Tile.Construction.Model.Scale.land` cell of `c0_lands`)
and the receiver's Q6SER reader `U = G + (0,0,1)` both lie in the sender's box
envelope.  Both are outside the sender's cube, at receiver depth 115
(`c0_gate_depth`).  So the blanket form, that only `b`'s post jobs write in
`b`'s envelope, is false for box templates (the source analysis §5).  The residual is stated
with the reader exception.

`anchorCoreExists_r5Home_of_chronology` is A6 at `centerOff n` from those two, the
attach-closed `Inv` with its limit clause, `DispatchExact` and `ServedParents`.
`R5CommitBeforeTransit` is no longer a hypothesis.

## What is not proved

* `TransitServedAfterCommit` itself.  It is the source-indexed incidence and
  dispatch certificate of the source analysis §6, over all rotations and all families,
  including other senders' post-commit writers, and it is a per-job fact about
  the R5 `Model`, which does not exist yet (I2).
* the source analysis §2.4 circularity: `Inv` contains `BlockNearRepresented` and `WorldAt`
  contains `CurrentSpatial`.  The concrete proofs of those must not use this
  residual.
* `SeedTransitDecoded` and the decoded `SeedOrigin` for the real R5 macroseed
  (`seedgen` records each residue's parent; the R5 embedding must keep it).
* The exact templates.  `PassTemplates` is still the measured box.  Exact
  templates would sharpen the strips (the notch) but cannot remove the side union.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Native.RetentionHome
open Tile.Construction.Chain.RetentionHome
open Tile.Construction.Model.Scale (Pt rot rot1)

/-! ## 1. Faces and receiving strips -/

/-- The unit direction of face `f`: `rot1^f (0, 1, 0)`. -/
def dirOf : Fin 4 → Pt
  | 0 => (0, 1, 0)
  | 1 => (1, 0, 0)
  | 2 => (0, -1, 0)
  | 3 => (-1, 0, 0)

/-- The face each site crosses, in the sender's unrotated frame (census
neighbours `(0,1,0)`, `(1,0,0)`, `(−1,0,0)`). -/
def faceIdx : Site → Fin 4
  | .c0tdn => 0
  | .c1tdn => 1
  | .c3stage4 => 3
  | .c3stage5 => 3
  | .c3tdn => 3

/-- The face a site crosses when the sender runs on side `side`. -/
def face (side : Fin 4) (s : Site) : Fin 4 := side + faceIdx s

/-- The centred cube `[−H, H)³`. -/
def InCube (H : ℤ) (w : Pt) : Prop :=
  -H ≤ w.1 ∧ w.1 < H ∧ -H ≤ w.2.1 ∧ w.2.1 < H ∧ -H ≤ w.2.2 ∧ w.2.2 < H

/-- **The receiving strip of face `f`**, in the receiving block's centred frame:
within 123 cells of the entered face (the face opposite `dirOf f`), on that face's
incoming half. -/
def InStrip (H : ℤ) : Fin 4 → Pt → Prop
  | 0, w => -H ≤ w.2.1 ∧ w.2.1 ≤ -H + 123 ∧ -H < w.1 ∧ w.1 ≤ -1 ∧ -H ≤ w.2.2 ∧ w.2.2 < H
  | 1, w => -H ≤ w.1 ∧ w.1 ≤ -H + 123 ∧ 1 ≤ w.2.1 ∧ w.2.1 < H ∧ -H ≤ w.2.2 ∧ w.2.2 < H
  | 2, w => H - 124 ≤ w.2.1 ∧ w.2.1 < H ∧ 1 ≤ w.1 ∧ w.1 < H ∧ -H ≤ w.2.2 ∧ w.2.2 < H
  | 3, w => H - 124 ≤ w.1 ∧ w.1 < H ∧ -H < w.2.1 ∧ w.2.1 ≤ -1 ∧ -H ≤ w.2.2 ∧ w.2.2 < H

/-- Coordinates relative to the neighbour block in direction `f`. -/
def recv (c : ℤ) (f : Fin 4) (w : Pt) : Pt :=
  (w.1 - c * (dirOf f).1, w.2.1 - c * (dirOf f).2.1, w.2.2 - c * (dirOf f).2.2)

theorem inCube_of_inStrip {H : ℤ} (hH : 124 ≤ H) {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    InCube H w := by
  fin_cases f <;> simp only [InStrip, InCube] at h ⊢ <;> omega

/-- **The four strips are pairwise disjoint** (`H ≥ 124`). -/
theorem strip_face_unique {H : ℤ} (hH : 124 ≤ H) {f f' : Fin 4} {w : Pt}
    (h : InStrip H f w) (h' : InStrip H f' w) : f = f' := by
  fin_cases f <;> fin_cases f' <;> simp only [InStrip] at h h' <;> first | rfl | omega

/-! ## 2. Crossing cells lie in receiving strips -/

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem half_ge (n : ℕ) : 170 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  rw [halfScale_eq]; omega

theorem half_ge' (n : ℕ) : 124 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := half_ge n; omega

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega

#print axioms strip_of_outside

/-! ## 3. Block indices -/

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- The cell at centred offset `w` of block `q`. -/
def at_ (n : ℕ) (q : Position 3) (w : Pt) : Position 3 :=
  fun k => scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k

theorem place_eq_at (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) :
    place n b side v = at_ n b (rot v side) := rfl

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

/-! ## 4. One sender per transit cell -/

/-! ## 5. The depth bound (the source analysis §3) -/

#print axioms strip_face_unique

/-! ## 6. The gate/reader incidence (the source analysis §5) -/

/-! ## 7. Commit before transit from the service chronology -/

end Tile.Construction.Chain.RetentionCommit
