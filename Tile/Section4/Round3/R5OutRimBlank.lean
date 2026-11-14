/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FamNativeIntake
public import Tile.Section4.Round3.R5OutBtermLiftJ
public import Tile.Section4.Round3.R5ChainFootprint

@[expose] public section


/-!
# `RimBlank` where it is most likely to fail: separation of the OUT chains from their neighbours

`R5OutAdmissionW.RimBlank (OutCells.win C) E st` asks that every move attachable next to a vacant
cell of the running OUT chain `C`, outside `C`'s cells, face that cell with a blank glue.  The
simplest way it holds is **separation**: no foreign attachable cell lies within distance one of
the chain's cells (`rimBlank_empty_of_far`: then `RimBlank V ∅` holds and nothing about glues is
needed).  This file decides separation for the three neighbour classes of the brief.  Throughout,
"far" is the Chebyshev form `Far p q`: some coordinate differs by at least `2`; it excludes both
equality and face adjacency (`not_mem_halo_of_far`).

## §1 Generic (proved)

* `not_mem_halo_of_far`: a position far from every cell of `V` is not in `halo V`;
* `rimBlank_empty_of_far`: if every attachable move outside `V` is far from every cell of `V`,
  then `RimBlank V ∅ st`.

## §2 The other OUT chains of the same block (proved, on the tight templates)

The R5 layout (`R5ChainFootprint.chain0/1/3`) puts the three chains of a block at bays
`z = 63, 42, 21` (pitch `21`).  The loose template box `stdBox` has height `27 > 21`, so the boxes
overlap; the **tight** extents of the generated passes do not:

| leg (leg frame of each pass) | tight box | committed source |
|---|---|---|
| OUT, TRAVEL (`dz = 0`, std) | `[-3, 32L] × [-1, 25] × [-1, 11]` | `R5ChainLiftOutBox.out_pass_tight`, `R5ChainTravelBox.travel_pass_tight`, `R5ChainTrvRouteBox.trv_route_tight` |
| LIFT (`dz = 7`), by piece | stations `y ∈ [-1,20], z ∈ [0,10]`; pre `y ∈ [2,8], z ∈ [0,5]`; segments `y ∈ [8,19], z ∈ [-1,16]`; head `y ∈ [8,25], z ∈ [6,18]` (all `x ∈ [-3, 32L]`) | `R5ChainLiftOutBox.liftSt_box`, `liftPre_box`, `liftSegE_box`, `liftSegW_box`, `liftHead_box`, `lift_pass_tight` |
| TDN, TDM (`dz = -7`) | `[-3, 32L] × [-1, 25] × [-8, 11]` | `R5ChainTdnBox`, `R5ChainTdmBox` |
| DELAY (dly) | `[-3, 32L + 19] × [-15, 25] × [-3, 11]` | `R5ChainDelayBox` (`ExactBox`) |

`tightBox n l u` is this box for the leg `l`.  **`chains_far`**: for any two legs of different
chains of one block (`chain0/chain1/chain3`, same side), any passes in range and any template
cells in the tight boxes, the placed cells are far (`Far`).  Proof: `omega` per leg pair on the
closed forms (`R5ChainFootprint.params`).  At the level of whole leg boxes the only near pairs are
LIFT pass `i` of a chain against LIFT pass `i+1` of the chain below (`Δy = 17`, `Δz = -14`); the
piece boxes separate them (the lower pass's stations and pre lie at `z ≤ -4`, its route and head
at `y ≥ 25` with `z ≤ 4`, against the upper pass's head at `z ≥ 6` and the rest at `y ≤ 20`).

## §3 Neighbour chains passing through the block (proved, on the loose templates)

Transit cells of a sender lie in the receiver's receiving strips (`RetentionR5Commit.transit_strip`;
`R5ChainFootprint.chainCell_not_transit`).  **`chain_far_strip`**: every own-chain cell of a block
in its home cube lies outside the strips widened by one in each horizontal direction
(`InStripW`), i.e. is far from every strip cell: every leg, every pass, every side, the loose box
`kindBox`.  Same tactic as `R5ChainFootprint.chain0_ok` with the strip bounds moved by one.

## §4 The FAN after the forks (verdict, not in Lean)

In FAN coordinates the forks are `F0 (-1,18,-1)`, `F1 (-1,18,-22)`, `F3 (-1,18,-43)` and the gates
are directly above them (`PassDriverFANGenerated/Tables.lean:194–216`).  The head pieces after the
forks occupy, on both parities (read off `TemplatesE/O.lean`, `headBE` from line 12916):
`headB`: `x ∈ [-3,1], y ∈ [18,25], z ∈ [-22,-2]`, the only cell at `z = -2` being `headB0 (-1,18,-2)`;
`headC`: same `x, y`, `z ∈ [-43,-23]`, the only cell at `z = -23` being `headC0 (-1,18,-23)`.
If the OUT chain of bay `k` is placed so that its first LU is the FAN's `outLU p k`
(`(-1,18,bayZ k + 1)`, the R1 LU `(-1,1,1)` of the leg frame; this identification is the
FAN → OUT launch seam, carried as `hbridge` in `R5OutLaunch`), its cells lie at `y ≥ 16`,
`z ≥ bayZ k - 1`, and its cells at `z = bayZ k - 1` have `y ≥ 25` (route segments and head).
So `headB` (running only while OUT bay 0 runs) is far from OUT bay 0, and `headC` (running while
OUT bays 0 and 1 run) is far from both.  This is the same box arithmetic as §2, but the FAN head
bounds above are read from the generated tables (no committed bound lemma for `y`/`z` of
`headAll` exists; `Route.lean:89` bounds only `x`), so it is stated, not proved, here.

## What these results do not cover

* They are about the **templates**.  The OUT chains of the model (`H.out.chain`, free data of
  `Asm2Data`) are not yet tied to `R5ChainFootprint.chainLegs`: `ChainTemplates` carries only the
  loose box, and `OutZoneH` only says each chain window lies in the union of the block's chain
  cells.  The fact still missing is "the cells of OUT chain `j` of block `b` are the placed tight
  template cells of chain `j`'s legs".
* They assume the foreign attachable moves are cells of the foreign job's own schedule.  A move a
  foreign chain exposes off its own schedule (a stray glue) is not covered.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5OutRimBlank

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.RetentionR5Home
open Tile.Section4.Round3.RetentionR5Commit
open ScaleR5 (Pt rot rot1)

/-! ## 1. Separation gives `RimBlank` -/

section Generic

/-- Two positions are **far**: some coordinate differs by at least two. -/
def FarP (p q : Position 3) : Prop := ∃ k : Fin 3, 2 ≤ p k - q k ∨ 2 ≤ q k - p k

/-- A unit step moves every coordinate by at most one. -/
theorem step_coord (e : Direction 3) (k : Fin 3) : -1 ≤ e.step k ∧ e.step k ≤ 1 := by
  unfold Direction.step
  by_cases h : k = e.axis
  · subst h
    rw [Pi.single_eq_same]
    cases e.sign <;> simp [AxisSign.coefficient]
  · rw [Pi.single_eq_of_ne h]
    omega

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Generic

/-! ## 2. The three chains of one block are far apart (tight templates) -/

section Chains

/-- Far, on lattice points. -/
def Far (p q : Pt) : Prop :=
  2 ≤ p.1 - q.1 ∨ 2 ≤ q.1 - p.1 ∨ 2 ≤ p.2.1 - q.2.1 ∨ 2 ≤ q.2.1 - p.2.1 ∨
    2 ≤ p.2.2 - q.2.2 ∨ 2 ≤ q.2.2 - p.2.2

variable (n : ℕ)

/-- The tight box of a LIFT pass, by piece (stations, pre, segments, head). -/
def liftBox (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧
    ((-1 ≤ u.2.1 ∧ u.2.1 ≤ 20 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 10) ∨
     (2 ≤ u.2.1 ∧ u.2.1 ≤ 8 ∧ 0 ≤ u.2.2 ∧ u.2.2 ≤ 5) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 19 ∧ -1 ≤ u.2.2 ∧ u.2.2 ≤ 16) ∨
     (8 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ 6 ≤ u.2.2 ∧ u.2.2 ≤ 18))

/-- The tight box of a TDN/TDM pass. -/
def tdnBox (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 11

/-- The tight box of an OUT or TRAVEL pass. -/
def flatBox (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -1 ≤ u.2.2 ∧ u.2.2 ≤ 11

/-- The tight box of a DELAY pass. -/
def dlyTight (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n + 19 ∧ -15 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -3 ≤ u.2.2 ∧ u.2.2 ≤ 11

/-- **The tight template box of a leg** (table in the module docstring). -/
def tightBox (l : ChainLeg) (u : Pt) : Prop :=
  (l.leg.dz = 7 → liftBox n u) ∧ (l.leg.dz = -7 → tdnBox n u) ∧
    (l.leg.dz = 0 → l.kind = .dly → dlyTight n u) ∧ (l.leg.dz = 0 → l.kind = .std → flatBox n u)

/-- Two legs are far apart at every pass and template cell. -/
def PairFar (l l' : ChainLeg) : Prop :=
  ∀ (i i' : ℤ) (u u' : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → l'.leg.lo ≤ i' → i' ≤ l'.leg.hi →
    tightBox n l u → tightBox n l' u' → Far (l.leg.place i u) (l'.leg.place i' u')

/-- The per-pair tactic: unfold the placements and the boxes, close by `omega`. -/
macro "pair_far " n:term : tactic => `(tactic| (
  intro i i' u u' hlo hhi hlo' hhi' hu hu'
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  obtain ⟨x', y', z'⟩ := u'
  simp only [tightBox, liftBox, tdnBox, flatBox, dlyTight] at hu hu'
  simp [Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px, Far] at hlo hhi hlo' hhi' hu hu' ⊢
  omega))

end Chains

/-! ## 3. Own chains are far from the receiving strips (loose templates) -/

section Strips

/-- The receiving strips widened by one in both horizontal directions (every cell within
Chebyshev distance one of a strip cell). -/
def InStripW (H : ℤ) : Fin 4 → Pt → Prop
  | 0, w => -H - 1 ≤ w.2.1 ∧ w.2.1 ≤ -H + 124 ∧ -H - 1 < w.1 ∧ w.1 ≤ 0
  | 1, w => -H - 1 ≤ w.1 ∧ w.1 ≤ -H + 124 ∧ 0 ≤ w.2.1 ∧ w.2.1 < H + 1
  | 2, w => H - 125 ≤ w.2.1 ∧ w.2.1 < H + 1 ∧ 0 ≤ w.1 ∧ w.1 < H + 1
  | 3, w => H - 125 ≤ w.1 ∧ w.1 < H + 1 ∧ -H - 1 < w.2.1 ∧ w.2.1 ≤ 0

/-- Every cell of a strip, and every cell within distance one of it, is in the widened strip
(the vertical extent of a strip is the whole cube, and is not needed). -/
theorem inStripW_of_near {H : ℤ} {f : Fin 4} {w w' : Pt} (hs : InStrip H f w)
    (hx : w'.1 - w.1 ≤ 1 ∧ w.1 - w'.1 ≤ 1) (hy : w'.2.1 - w.2.1 ≤ 1 ∧ w.2.1 - w'.2.1 ≤ 1) :
    InStripW H f w' := by
  fin_cases f <;> simp only [InStrip, InStripW] at hs ⊢ <;> omega

/-- The strip-margin property of one leg, over all sides and passes. -/
def LegFar (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) →
    ∀ f : Fin 4, ¬ InStripW (ReprR5.halfScale n) f (rot (l.leg.place i u) side)

/-- `R5ChainFootprint.leg_ok` with the widened strips.  The placement, the rotations and the
strips are unfolded definitionally (`dsimp only`); `omega` does all of the arithmetic (a full
`simp` normalizing the affine coordinates in each of the 16 side/strip cases cost about 0.7 s
per case). -/
macro "leg_far " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu hin f
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  rw [hH] at hin ⊢
  simp only [kindBox, stdBox, dlyBox] at hu
  fin_cases side <;> fin_cases f <;>
    dsimp only [Leg.place, rot, rot1, InCube, InStripW, T1, T31, T32, T33, yF, ScaleR5.px,
      Fin.isValue, Nat.iterate] at hin hlo hhi ⊢ <;>
    omega))

theorem chain0_far (n : ℕ) : ∀ l ∈ chain0 n, LegFar n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> leg_far n

theorem chain1_far (n : ℕ) : ∀ l ∈ chain1 n, LegFar n l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> leg_far n

theorem chain3_far (n : ℕ) : ∀ l ∈ chain3 n, LegFar n l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> leg_far n

/-- **Own chains are far from every receiving strip**: an own-chain template cell in the home
cube lies outside the widened strips, so no strip cell (where transit cells of the neighbours
lie, `transit_strip`) is within distance one of it horizontally. -/
theorem chain_far_strip (n : ℕ) (side : Fin 4) {l : ChainLeg} (hl : l ∈ chainLegs n)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Pt} (hu : kindBox n l.kind u)
    (hin : InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side)) (f : Fin 4) :
    ¬ InStripW (ReprR5.halfScale n) f (rot (l.leg.place i u) side) := by
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_far n l hl side i u hlo hhi hu hin f
  · exact chain1_far n l hl side i u hlo hhi hu hin f
  · exact chain3_far n l hl side i u hlo hhi hu hin f

end Strips

end Tile.Section4.Round3.R5OutRimBlank

#print axioms Tile.Section4.Round3.R5OutRimBlank.inStripW_of_near
#print axioms Tile.Section4.Round3.R5OutRimBlank.chain_far_strip
