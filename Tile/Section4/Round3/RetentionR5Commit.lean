/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.RetentionR5Home

@[expose] public section


/-!
# R5 transit: one sender per cell, receiving strips, and commit before transit

`RetentionR5Home` builds the R5 support home from the transit relation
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
`n`, that chain 0's final TDN gate `G` (the `ScaleR5.land` cell of `c0_lands`) and
the receiver's Q6SER reader `U = G + (0,0,1)` both lie in the sender's box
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

namespace Tile.Section4.Round3.RetentionR5Commit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.Round3 Tile.Section4.Round3.RetentionHome
open Tile.Section4.Round3.RetentionR5Home
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)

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
    (ScaleR5.scaleR5 n : ℤ) = 2 * ReprR5.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem half_ge (n : ℕ) : 170 ≤ ReprR5.halfScale n := by
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  rw [halfScale_eq]; omega

theorem half_ge' (n : ℕ) : 124 ≤ ReprR5.halfScale n := by
  have := half_ge n; omega

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (ReprR5.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (ReprR5.halfScale n) (face side s)
      (recv (ScaleR5.scaleR5 n) (face side s) (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      ScaleR5.px] at hlo hhi hout ⊢ <;>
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
  fun k => scaleInt (ReprR5.blockScale n) * q k + ReprR5.halfScale n + vec w k

theorem place_eq_at (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) :
    place n b side v = at_ n b (rot v side) := rfl

theorem scaleInt_eq (n : ℕ) :
    scaleInt (ReprR5.blockScale n) = (ScaleR5.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (ReprR5.halfScale n) w) :
    blockIndex (ReprR5.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (ReprR5.blockScale n) * q k + ReprR5.halfScale n + vec w k) /
    scaleInt (ReprR5.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (ScaleR5.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

/-- **A transit cell sits in a receiving strip of its geometric block**, which is
the sender's neighbour across the crossed face. -/
theorem transit_strip {n : ℕ} {tpl : PassTemplates n} {b p : Position 3}
    (h : r5Transit n tpl b p) :
    ∃ (f : Fin 4) (r : Pt), InStrip (ReprR5.halfScale n) f r ∧
      p = at_ n (b + vec (dirOf f)) r ∧
      blockIndex (ReprR5.blockScale n) p = b + vec (dirOf f) := by
  obtain ⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩ := h
  have hout : ¬ InCube (ReprR5.halfScale n) (rot ((leg n s).place i u) side) := by
    intro hin
    exact hne (by rw [place_eq_at]; exact blockIndex_at n b hin)
  have hs := strip_of_outside n side s i u hlo hhi (tpl.box s i u hu) hout
  refine ⟨face side s, _, hs, by rw [place_eq_at, at_recv n b (face side s)], ?_⟩
  rw [place_eq_at, at_recv n b (face side s)]
  exact blockIndex_at n _ (inCube_of_inStrip (half_ge' n) hs)

/-! ## 4. One sender per transit cell -/

theorem eq_zero_of_mul_lt {c e : ℤ} (hc : 0 < c) (h1 : -c < c * e) (h2 : c * e < c) :
    e = 0 := by
  rcases lt_trichotomy e 0 with he | he | he
  · have : c * e ≤ c * (-1) := mul_le_mul_of_nonneg_left (by omega) hc.le
    linarith
  · exact he
  · have : c * 1 ≤ c * e := mul_le_mul_of_nonneg_left (by omega) hc.le
    linarith

/-- Two cube offsets of two blocks naming the same cell: same block, same offset. -/
theorem at_injective (n : ℕ) {q q' : Position 3} {r r' : Pt}
    (hr : InCube (ReprR5.halfScale n) r) (hr' : InCube (ReprR5.halfScale n) r')
    (h : at_ n q r = at_ n q' r') : q = q' ∧ r = r' := by
  have hb := blockIndex_at n q hr
  rw [h, blockIndex_at n q' hr'] at hb
  subst hb
  refine ⟨rfl, ?_⟩
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [at_, vec] at e0 e1 e2
  simp at e0 e1 e2
  obtain ⟨a, b, c⟩ := r
  obtain ⟨a', b', c'⟩ := r'
  simp only at e0 e1 e2
  rw [e0, e1, e2]

/-- **One sender per transit cell** (the source analysis §3.3 `ForeignFunctional` for the
four-rotation union), for every `n` and every template in the pass box. -/
theorem r5Transit_functional {n : ℕ} {tpl : PassTemplates n} {b b' p : Position 3}
    (h : r5Transit n tpl b p) (h' : r5Transit n tpl b' p) : b = b' := by
  obtain ⟨f, r, hs, hp, -⟩ := transit_strip h
  obtain ⟨f', r', hs', hp', -⟩ := transit_strip h'
  obtain ⟨hq, hrr⟩ := at_injective n (inCube_of_inStrip (half_ge' n) hs)
    (inCube_of_inStrip (half_ge' n) hs')
    (hp.symm.trans hp')
  subst hrr
  have hff := strip_face_unique (half_ge' n) hs hs'
  subst hff
  simpa using hq

/-- **The R5 home of a transit cell is its sender.** -/
theorem r5Home_eq_of_transit {n : ℕ} {tpl : PassTemplates n} {b p : Position 3}
    (h : r5Transit n tpl b p) : r5Home n tpl p = b :=
  supportHome_eq_of_unique h (fun _ h' => r5Transit_functional h' h)

/-! ## 5. The depth bound (the source analysis §3) -/

/-- The inner core: depth at least 124 from every lateral face. -/
def InnerCore (H : ℤ) (w : Pt) : Prop :=
  -H + 124 ≤ w.1 ∧ w.1 ≤ H - 125 ∧ -H + 124 ≤ w.2.1 ∧ w.2.1 ≤ H - 125

theorem not_innerCore_of_inStrip {H : ℤ} {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    ¬ InnerCore H w := by
  fin_cases f <;> simp only [InStrip, InnerCore] at h ⊢ <;> omega

/-- **No transit cell is in the inner core of its geometric block**: every
crossing cell of every sender (all sides, sites, passes, box templates) lies
within 123 cells of a lateral face of the block it occupies, for every `n`. -/
theorem transit_not_innerCore {n : ℕ} {tpl : PassTemplates n} {b p : Position 3}
    (h : r5Transit n tpl b p) (r : Pt) (hr : InCube (ReprR5.halfScale n) r)
    (hp : p = at_ n (blockIndex (ReprR5.blockScale n) p) r) :
    ¬ InnerCore (ReprR5.halfScale n) r := by
  obtain ⟨f, r', hs, hp', hbi⟩ := transit_strip h
  rw [hbi] at hp
  obtain ⟨-, hrr⟩ := at_injective n hr (inCube_of_inStrip (half_ge' n) hs) (hp.symm.trans hp')
  subst hrr
  exact not_innerCore_of_inStrip hs

#print axioms strip_face_unique
#print axioms transit_strip
#print axioms r5Transit_functional
#print axioms r5Home_eq_of_transit
#print axioms transit_not_innerCore

/-! ## 6. The gate/reader incidence (the source analysis §5) -/

/-- **The chain-0 final gate and the receiver's Q6SER reader lie in the sender's
TDN box**, for every `n`.  The final gate is `ScaleR5.land`'s landing cell
`G = (px − 1, 17h + 285, 0)` (`c0_lands`), and the reader `U = G + (0, 0, 1)` is
directly above it.  Both are cells of pass 11 of the chain-0 TDN leg with
box-template offsets `(−1, 18, −7)` and `(−1, 18, −6)`. Both lie outside the
sender's cube (`17h + 285 ≥ H`), at receiver depth `115`, where `yd + 1 = −H + 115`.
So the whole-leg box envelope contains receiver pre-commit material. That is why
`TransitServedAfterCommit` has the receiver alternatives (B) and (C). -/
theorem c0_gate_reader_in_box (n : ℕ) (dz : ℤ) (h0 : 0 ≤ dz) (h1 : dz ≤ 1) :
    ∃ (i : ℤ) (u : Pt), (leg n .c0tdn).lo ≤ i ∧ i ≤ (leg n .c0tdn).hi ∧
      (-3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18) ∧
      (leg n .c0tdn).place i u =
        (((leg n .c0tdn).landing 12).1, ((leg n .c0tdn).landing 12).2.1,
          ((leg n .c0tdn).landing 12).2.2 + dz) := by
  have hL : (0 : ℤ) ≤ Lz n := by unfold Lz; positivity
  refine ⟨11, (-1, 18, -7 + dz), by simp [leg], by simp [leg], by simp only; omega, ?_⟩
  simp only [leg, Leg.place, Leg.landing, rot, Nat.zero_mod, Function.iterate_zero, id]
  ext <;> simp <;> ring

/-- The gate row in the sender frame is outside the sender's cube and at receiver
depth 115: `17h + 285 = H + 115` and `17h + 285 − c = −H + 115`. -/
theorem c0_gate_depth (n : ℕ) :
    ((leg n .c0tdn).landing 12).2.1 = ReprR5.halfScale n + 115 ∧
      ((leg n .c0tdn).landing 12).2.1 - ScaleR5.scaleR5 n = -ReprR5.halfScale n + 115 ∧
      ((leg n .c0tdn).landing 12).2.2 = 0 := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  simp [leg, Leg.landing, rot, hH, hc]
  constructor <;> ring

#print axioms c0_gate_reader_in_box
#print axioms c0_gate_depth

/-! ## 7. Commit before transit from the service chronology -/

section Chronology

open Tile.ATAM.R5Service

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+}
  {S : System 3 SL}
  {R : Representation 3 2 scale (Tile3 SL) (TileType 2 (GluePort TL))}
  {slice : SliceEmbedding 2 3}

/-- **Transit moves are served after the sender's commit** (source-indexed, the
three alternatives of the source analysis §3.2).  Every move served in a realized world at a
transit cell of `b` is

* (A) served by one of `b`'s own running jobs at a post-commit control; or
* (B) served by a job of a receiving block `q` whose input on some side `f` came
  through an edge `e` from `b` into `q` carrying that publication (the reader
  exception: the receiver's Q6SER reader sits inside the sender's TDN box,
  `c0_gate_reader_in_box`); or
* (C) served by a job of `q` whose input on side `f` is seeded, with recorded seed
  origin `b` (`SeedOrigin q f y`, `slice.embed y = b`).

The geometric or control certificate must produce the occurrence. This is not the
blanket claim that only `b` writes in its transit envelope, which is false for a
whole-leg box (the source analysis §5). -/
def TransitServedAfterCommit (M : Model S (TileType 2 (GluePort TL)))
    (SeedOrigin : Macro → Side → Macro → Prop)
    (transit : Position 3 → Position 3 → Prop) : Prop :=
  ∀ (st : S.State) (w : World M), S.Producible st → WorldAt R slice M w st →
    ∀ (q : Macro) (sl : Slot M.auxCount) (a : (M.family q sl).Args)
      (c : Cursor ((M.family q sl).program a)) (p : Position 3) (t : Tile3 SL),
      w.jobs q sl = JobMode.running a c →
      (p, t) ∈ ((M.family q sl).service a c.control).frontier c.phase →
      ∀ b, transit b p →
        (slice.embed q = b ∧ (M.family q sl).post a c.control) ∨
        (∃ (f : Side) (v : M.Payload) (e : Edge), (w.obs q).input f = some v ∧
          M.destination e = q ∧ M.receivingSide e = f ∧ w.publications e = some v ∧
          slice.embed e.1 = b) ∨
        (∃ (f : Side) (v : M.Payload) (y : Macro), (w.obs q).input f = some v ∧
          M.seedInput q f v ∧ SeedOrigin q f y ∧ slice.embed y = b)

variable (S R slice) in
/-- Seed cells at transit cells have a decoded sender. -/
def SeedTransitDecoded (transit : Position 3 → Position 3 → Prop) : Prop :=
  ∀ b p, transit b p → S.seedState.1 p ≠ none → DecodedOnSlice R slice S.seedState.1 b

/-- **Commit before transit, for any transit relation**, from the service
invariant, exact dispatch, the source-indexed chronology and decoded seed
origins. -/
theorem decoded_of_transit_move {M : Model S (TileType 2 (GluePort TL))}
    {SeedOrigin : Macro → Side → Macro → Prop}
    {transit : Position 3 → Position 3 → Prop}
    (hInv : ∀ st : S.State, S.Producible st → Inv R slice M st)
    (hD : DispatchExact R slice M)
    (hC : TransitServedAfterCommit (R := R) (slice := slice) M SeedOrigin transit)
    (hSO : ∀ q f y, SeedOrigin q f y → (R.represented slice S.seedState.1 y).isSome)
    (before : S.State) (p : Position 3) (t : Tile3 SL)
    (hb : S.Producible before) (hcan : S.CanAttach before p t)
    (b : Position 3) (htr : transit b p) :
    DecodedOnSlice R slice before.1 b := by
  obtain ⟨⟨w, hw⟩, -⟩ := hInv before hb
  obtain ⟨q, sl, a, c, -, hjob, -, hfr⟩ := (hD before hb w hw p t).1 hcan
  rcases hC before w hb hw q sl a c p t hjob hfr b htr with
    ⟨hq, hpost⟩ | ⟨f, v, e, -, -, -, hpub, he⟩ | ⟨f, v, y, -, -, hso, hy⟩
  · have hgood := hw.jobs q sl
    rw [hjob] at hgood
    have hcom := hgood.2.2.2.1 hpost
    exact ⟨q, hq, Option.isSome_iff_ne_none.mpr hcom⟩
  · exact ⟨e.1, he, Option.isSome_iff_ne_none.mpr (hw.publication_authorized e v hpub)⟩
  · exact DecodedOnSlice.mono (System.Produces.isSubconfiguration S hb) ⟨y, hy, hSO q f y hso⟩

variable {n : ℕ} {tpl : PassTemplates n}
  {R5 : Representation 3 2 (ReprR5.blockScale n) (Tile3 SL) (TileType 2 (GluePort TL))}

/-- **The P12 residual `R5CommitBeforeTransit`, from the service chronology.** -/
theorem r5CommitBeforeTransit_of_service {M : Model S (TileType 2 (GluePort TL))}
    (hseed : Inv R5 slice M S.seedState) (hclosed : WorldAttachClosed R5 slice M)
    (hlimit : ∀ run : S.OmegaSequence S.seedState,
      (∀ k, Inv R5 slice M (run.state k)) → Inv R5 slice M (run.limitState S))
    (hD : DispatchExact R5 slice M)
    {SeedOrigin : Macro → Side → Macro → Prop}
    (hC : TransitServedAfterCommit (R := R5) (slice := slice) M SeedOrigin (r5Transit n tpl))
    (hSO : ∀ q f y, SeedOrigin q f y → (R5.represented slice S.seedState.1 y).isSome)
    (hST : SeedTransitDecoded S R5 slice (r5Transit n tpl)) :
    R5CommitBeforeTransit S R5 slice tpl where
  seed := hST
  placement before p t hb hcan b htr :=
    decoded_of_transit_move (fun _ hst => inv_of_producible hseed hclosed hlimit hst)
      hD hC hSO before p t hb hcan b htr

/-- **A6 for the R5 home from the service chronology**: the attach-closed `Inv`
with its limit clause, `DispatchExact`, `ServedParents` for the R5 home, the
per-job chronology `TransitServedAfterCommit` and the seed fact.
`R5CommitBeforeTransit` is derived, not assumed. -/
theorem anchorCoreExists_r5Home_of_chronology (htemperature : S.TemperatureOne)
    {M : Model S (TileType 2 (GluePort TL))}
    (hseed : Inv R5 slice M S.seedState) (hclosed : WorldAttachClosed R5 slice M)
    (hlimit : ∀ run : S.OmegaSequence S.seedState,
      (∀ k, Inv R5 slice M (run.state k)) → Inv R5 slice M (run.limitState S))
    (hD : DispatchExact R5 slice M)
    {SeedOrigin : Macro → Side → Macro → Prop}
    (hC : TransitServedAfterCommit (R := R5) (slice := slice) M SeedOrigin (r5Transit n tpl))
    (hSO : ∀ q f y, SeedOrigin q f y → (R5.represented slice S.seedState.1 y).isSome)
    (hST : SeedTransitDecoded S R5 slice (r5Transit n tpl))
    (hS : ServedParents S R5 slice M (r5Home n tpl)) :
    AnchorCoreExists R5 slice (ReprR5.centerOff n) S :=
  anchorCoreExists_r5Home_of_service htemperature
    (r5CommitBeforeTransit_of_service hseed hclosed hlimit hD hC hSO hST)
    hseed hclosed hlimit hD hS

end Chronology

#print axioms decoded_of_transit_move
#print axioms r5CommitBeforeTransit_of_service
#print axioms anchorCoreExists_r5Home_of_chronology

end Tile.Section4.Round3.RetentionR5Commit
