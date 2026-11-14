/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# P14 on the R5 candidate platform: the block side `c(n)` in closed form

`ScaleArithmetic` proves the polynomial scale for an abstract affine layout
`c = K·L + K'` with one counter width.  This file instantiates the R5 candidate
(`R5.md` §1.4 and §6.2; R4 §6.2) with its actual pass counts and station
distances and proves, for **every** `n`, an explicit quadratic bound.

## The arithmetic

* the pass schedule has `R(n) = n + 14` rows of pitch 17 before LIFT
  (`yF = yd + 17R`);
* a word with counter widths `w` (stored counters) and `wh` (the radius
  counter) has `L(n,w,wh) = 1 + 6·(4n² + 5n + 4 + 15(1+2w) + wh + 3)` symbols;
* the radius is `a = min {u ≥ 32L + 17R + 320 : u ≡ 6 (mod 17)}`, the pitch
  (block side) `c = min {u ≥ 2a + 210 : u ≡ 0 (mod 17)}`, and the Q6 height
  `h = (a − 57)/17`.

The widths are the bit lengths of the largest stored counter and of `h`; they
are obtained, as in `gate1_census.py`'s `fixed`, by iterating the width map
from `(1,1)`.

## The counters come from the port equations

The stored counters are not free: the chains `k = 0, 1, 3` are the three
landing routes of the **margin-17 route walker** (the adopted G1 seam repair;
`design-round5/G1/RESULT.md:153-180`, `G1/shift_layout.py:7-36`'s
`trace`/`solve`, margin `= 17`), which starts the walker at
`px = −(32L + 17)` instead of the original `gate1_census.land`'s
`px = −32L` (row pitch 17, per-symbol pitch 32, DELAY constants `C = 20`,
`DX = 13`, three pre-FAN rows `ν = 3`, TDN counts `(12, 9, 3)`, z-bands
`(84, 63, 42)`), and a chain's counters are fixed by requiring its landing to
be the port `want k`.  `land` below transcribes that route computation;
`land_chain0/1/3` evaluate it symbolically, and `port_chain0/1/3_iff` show
the solver's answer is **unique** and equals the closed form `counters`:

* chain 0: `[2h+1−R, 2]`; chain 1: `[h−R+1, h+4, 2]`;
  chain 3: `[h−R+3, 3, 3, h+15, 2]`;

so the maximal counter is `2h + 1 − R`.  (Chain 0's counters are unchanged by
the margin, since its route never resets `ox`: the margin shift only ever
enters the *first* corner turn's contribution, unrotated, and lands purely
in the final `x`-coordinate, which chain 0's port equation leaves
unconstrained. Chains 1 and 3 each take a corner at their first stage, so
the margin shifts their `x`-equation constant by `−17`, moving the solved
`y`/`x` counters by `+1` compared to the old `px = −32L` solution.)

## Results

* `radius_eq`, `pitch_eq`: `a = 17h + 57`, `c = 34h + 340` exactly;
* `pitch_affine`: `c = 64L + 34R + δ` with `866 ≤ δ ≤ 898`, and `c ≤ 65L + 1374`;
* `widths_fixed`, `widths_least`, `widths_le_trial`: the iterated widths are
  the least fixed pair `≥ (1,1)` and are at most `W(n) = 20 + 2·size n`;
* **`scaleR5_le_sq`**: `c(n) ≤ 275264·n²` for every `n ≥ 1` (R5's constant);
* `wordLengthR5_le_rhs`, `scaleR5_le_sq_of_scaleArithmetic`: the R5 word is a
  sub-fixed point of `ScaleArithmetic`'s `rhs` for `K = 65, K' = 1374,
  A = 186`, so the abstract core also yields `c(n) = O(n²)`;
* `radius_slack_bounds`: the margin-17 repair leaves `a − |px| − 17R ∈ [303, 319]`,
  still strictly positive;
* `check_n1` … `check_n64`: the scale closed form (`widths`, `wordLengthR5`,
  `radiusR5`, `scaleR5`, `heightR5`, `maxCounter`) reproduces
  `scale_bound.json`/`gate1_census.json` at `n = 1, 2, 3, 64`; `check_n1`'s
  port counters instead reproduce the margin-17 `shift_layout.py`'s
  `solve(1)` (`G1/shift-layout.json`), and `land_matches_shift_layout_n1`
  cross-checks the route walker itself against that same executed Python.

Scope: this is the arithmetic of the candidate layout.  It says nothing about
geometric clearance of the ground footprints (G1), which R5 leaves open (and
which the margin-17 repair itself does not close: G1 still fails on the
retained D-prime/Q6SER collision, `G1/RESULT.md`).
-/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace Round3

/-! ## A companion lemma for the abstract core -/

namespace Scale

end Scale

namespace ScaleR5

/-! ## Parameters of the candidate layout -/

/-- The number of 17-pitch pass rows before LIFT: `R(n) = n + 14` (PFX offset,
SELECT/ALIGN/PACE, nine FUP, FAN and OUT). -/
def passRows (n : ℕ) : ℕ := n + 14

/-- The word length for target size `n` and counter widths `w` (stored
counters) and `wh` (the radius counter):
`L = 1 + 6·(4n² + 5n + 4 + 15(1 + 2w) + wh + 3)`. -/
def wordLength (n w wh : ℕ) : ℕ :=
  1 + 6 * (4 * n ^ 2 + 5 * n + 4 + 15 * (1 + 2 * w) + wh + 3)

/-- The least `u ≥ v` with `u ≡ r (mod 17)` (for `r < 17`); this is Python's
`up(v, r) = v + (r − v) % 17`, written without integer subtraction. -/
def roundUp17 (v r : ℕ) : ℕ := v + (r + 16 * v) % 17

/-- The radius `a = min {u ≥ 32L + 17R + 320 : u ≡ 6 (mod 17)}`. -/
def radius (n w wh : ℕ) : ℕ :=
  roundUp17 (32 * wordLength n w wh + 17 * passRows n + 320) 6

/-- The block side (pitch) `c = min {u ≥ 2a + 210 : u ≡ 0 (mod 17)}`. -/
def pitch (n w wh : ℕ) : ℕ := roundUp17 (2 * radius n w wh + 210) 0

/-- The Q6 height `h = (a − 57)/17`: the number of Q6 continue passes. -/
def height (n w wh : ℕ) : ℕ := (radius n w wh - 57) / 17

/-! ## Rounding and the exact form of `a` and `c` -/

/-- `roundUp17 v r` is the least `u ≥ v` in the residue class `r`. -/
theorem roundUp17_spec (v r : ℕ) (hr : r < 17) :
    v ≤ roundUp17 v r ∧ roundUp17 v r < v + 17 ∧ roundUp17 v r % 17 = r := by
  unfold roundUp17; omega

/-- `roundUp17` is monotone. -/
theorem roundUp17_mono {v v' : ℕ} (r : ℕ) (_hr : r < 17) (h : v ≤ v') :
    roundUp17 v r ≤ roundUp17 v' r := by
  unfold roundUp17; omega

/-- The word length is linear in the widths:
`L = (24n² + 30n + 133) + 180w + 6wh`. -/
theorem wordLength_eq (n w wh : ℕ) :
    wordLength n w wh = wordLength n 0 0 + 180 * w + 6 * wh := by
  unfold wordLength; ring

/-- The radius window: `32L + 17R + 320 ≤ a ≤ 32L + 17R + 336`. -/
theorem radius_bounds (n w wh : ℕ) :
    32 * wordLength n w wh + 17 * passRows n + 320 ≤ radius n w wh ∧
    radius n w wh ≤ 32 * wordLength n w wh + 17 * passRows n + 336 := by
  have := roundUp17_spec (32 * wordLength n w wh + 17 * passRows n + 320) 6 (by norm_num)
  unfold radius; omega

/-- **`a = 17h + 57` exactly.** -/
theorem radius_eq (n w wh : ℕ) : radius n w wh = 17 * height n w wh + 57 := by
  have h1 := roundUp17_spec (32 * wordLength n w wh + 17 * passRows n + 320) 6 (by norm_num)
  have h2 := radius_bounds n w wh
  unfold height; unfold radius at *; omega

/-- **`c = 34h + 340` exactly** (the residue rounding adds 16 to `2a + 210`). -/
theorem pitch_eq (n w wh : ℕ) : pitch n w wh = 34 * height n w wh + 340 := by
  have ha := radius_eq n w wh
  unfold pitch roundUp17; rw [ha]; omega

/-- The radius counter clears the pass rows: `h ≥ R + 16` (R5 needs `h > R + 15`
so that every stored counter is a natural number). -/
theorem passRows_add_le_height (n w wh : ℕ) : passRows n + 16 ≤ height n w wh := by
  have ha := radius_eq n w wh
  have hb := radius_bounds n w wh
  have hL : 1 ≤ wordLength n w wh := by unfold wordLength; omega
  omega

/-- **The affine form of the pitch.** `c = 64L + 34R + δ` with
`866 ≤ δ ≤ 898`, hence (as `L ≥ 34n`) `c ≤ 65L + 1374`. -/
theorem pitch_affine (n w wh : ℕ) :
    64 * wordLength n w wh + 34 * passRows n + 866 ≤ pitch n w wh ∧
    pitch n w wh ≤ 64 * wordLength n w wh + 34 * passRows n + 898 ∧
    pitch n w wh ≤ 65 * wordLength n w wh + 1374 := by
  have ha := radius_eq n w wh
  have hc := pitch_eq n w wh
  have hb := radius_bounds n w wh
  have hL : 34 * n ≤ wordLength n w wh := by unfold wordLength; nlinarith
  unfold passRows at *
  omega

/-! ## The landing routes and the port equations (`gate1_census.land`) -/

/-- Lattice points. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- One quarter turn `(x, y, z) ↦ (y, −x, z)`. -/
def rot1 (p : Pt) : Pt := (p.2.1, -p.1, p.2.2)

/-- Rotation by `j` quarter turns (Python `rot(p, j)`). -/
def rot (p : Pt) (j : ℕ) : Pt := rot1^[j % 4] p

/-- The starting z-band of chain `k` (`84, 63, 42` for `k = 0, 1, 3`). -/
def bandZ : ℕ → ℤ
  | 0 => 84
  | 1 => 63
  | _ => 42

/-- The TDN count of chain `k` (`12, 9, 3` for `k = 0, 1, 3`). -/
def tdn : ℕ → ℤ
  | 0 => 12
  | 1 => 9
  | _ => 3

/-- The stages after which chain `k` turns the corner through DELAY. -/
def turnAt : ℕ → ℕ → Bool
  | 1, 1 => true
  | 3, 1 => true
  | 3, 2 => true
  | 3, 3 => true
  | _, _ => false

/-- The DELAY station offsets `C = 20` and `DX = 13`. -/
def delayC : ℤ := 20

/-- See `delayC`. -/
def delayDX : ℤ := 13

/-- The route walker of `gate1_census.land`: stage `g` (from 1) with counter
`m` climbs `17(m+1)` rows; at the last stage it adds the TDN descent and
returns the landing cell (rotated into the current frame and translated by
the accumulated corner offset `T`); at a turning stage it records the DELAY
corner (with chain 3's extra 51-row, 21-level step at stage 2) and restarts in
the rotated frame. -/
def landAux (L : ℤ) (k len : ℕ) : ℕ → ℤ → ℤ → ℤ → ℕ → Pt → List ℤ → Option Pt
  | _, _, _, _, _, _, [] => none
  | g, ox, y, z, j, T, m :: ms =>
    let y' := y + 17 * (m + 1)
    if g = len then
      let v := rot (ox - 1, y' + 17 * tdn k + 1, z - 7 * tdn k) j
      some (v.1 + T.1, v.2.1 + T.2.1, v.2.2 + T.2.2)
    else if turnAt k g then
      let y'' := if k = 3 ∧ g = 2 then y' + 51 else y'
      let z' := if k = 3 ∧ g = 2 then z - 21 else z
      let v := rot (ox + 32 * L - 1 + delayDX, y'' + delayC + 32 * (L - 1), 0) j
      landAux L k len (g + 1) 0 0 z' (j + 1) (v.1 + T.1, v.2.1 + T.2.1, v.2.2 + T.2.2) ms
    else landAux L k len (g + 1) ox y' z j T ms

/-- **The margin-17 walker start** `px = −(32L + 17)` of the adopted G1 seam
repair (`G1/RESULT.md:153-180`, `G1/shift_layout.py:7-36`'s
`solve(n, margin=17)`: `ox = px = -32*L-margin`). This replaces the original
`gate1_census.land`'s unrepaired `ox = -32L`, which put the opposing TDN
staircases seven cells deep in an occupied-cell collision
(`G1/seam_review.py`, `G1/RESULT.md` "Opposing TDN staircases"). -/
def px (L : ℤ) : ℤ := -32 * L - 17

/-- `land(L, a, c, R, k, ms)` of the margin-17 `shift_layout.trace` (the
argument `c` is unused there and omitted): start at
`(px L, −a + 1 + 17R + 17·3, band k)`. -/
def land (L a R : ℤ) (k : ℕ) (ms : List ℤ) : Option Pt :=
  landAux L k ms.length 1 (px L) (-a + 1 + 17 * R + 17 * 3) (bandZ k) 0 (0, 0, 0) ms

/-- The port a chain must land on (Python `wants`, with the margin-17
`px = −(32L + 17)`). -/
def want (L a c : ℤ) : ℕ → Pt
  | 0 => (px L - 1, c - a + 2, 1)
  | 1 => (c - a + 2, -px L + 1, 1)
  | _ => (-c + a - 2, px L - 1, 1)

/-- The landing cell one level up (the LU sits at `z + 1`). -/
def lift (p : Pt) : Pt := (p.1, p.2.1, p.2.2 + 1)

/-- **The remaining radius slack after the margin-17 repair**,
`a − |px| − 17R = a − 32L − 17 − 17R`
(`G1/shift_layout.py`'s `remaining_radius_slack = p['a']-abs(px)-17*p['R']`),
lies in `[303, 319]` by the radius window `radius_bounds`: it is still
strictly positive, so the extra 17-cell margin does not consume the radius
clearance R5 leaves. -/
theorem radius_slack_bounds (n w wh : ℕ) :
    303 ≤ (radius n w wh : ℤ) - |px (wordLength n w wh : ℤ)| - 17 * passRows n ∧
    (radius n w wh : ℤ) - |px (wordLength n w wh : ℤ)| - 17 * passRows n ≤ 319 := by
  have h := radius_bounds n w wh
  have habs : |px (wordLength n w wh : ℤ)| = 32 * (wordLength n w wh : ℤ) + 17 := by
    have hL : (0:ℤ) ≤ (wordLength n w wh : ℤ) := Nat.cast_nonneg _
    unfold px
    rw [abs_of_nonpos (by linarith)]
    ring
  zify at h
  rw [habs]
  omega

/-- Chain 0's route evaluated symbolically. -/
theorem land_chain0 (L a R m0 m1 : ℤ) :
    land L a R 0 [m0, m1] = some (-32 * L - 18, 17 * R - a + 17 * m0 + 17 * m1 + 291, 0) := by
  simp [land, landAux, rot, tdn, bandZ, turnAt, px]
  all_goals (repeat' constructor)
  all_goals ring

/-- Chain 1's route evaluated symbolically (one corner). The margin shifts
the constant in the `x`-coordinate by `−17` relative to the original
`px = −32L` route (`200 → 183`), because the corner turn at stage 1 uses the
walker's *initial* `ox = px L`, unrotated (`j = 0` there), so it is the only
place the margin enters; it lands purely in `x`. -/
theorem land_chain1 (L a R m0 m1 m2 : ℤ) :
    land L a R 1 [m0, m1, m2] =
      some (17 * m1 + 17 * m2 + 183, 32 * L + 17 * R - a + 17 * m0 + 58, 0) := by
  simp [land, landAux, rot, rot1, tdn, bandZ, turnAt, delayC, delayDX, px]
  all_goals (repeat' constructor)
  all_goals ring

/-- Chain 3's route evaluated symbolically (three corners). Only the first
corner (stage 1) sees the margin-shifted initial `ox = px L`, unrotated; the
later two corners reset `ox` to `0` first. So, exactly as for chain 1, the
margin shifts only the `x`-coordinate's constant, by `−17` (`−30 → −47`); the
`y`-coordinate is unchanged. -/
theorem land_chain3 (L a R m0 m1 m2 m3 m4 : ℤ) :
    land L a R 3 [m0, m1, m2, m3, m4] =
      some (17 * m1 - 17 * m3 - 17 * m4 - 47,
        -32 * L + 17 * R - a + 17 * m0 - 17 * m2 + 39, 0) := by
  simp [land, landAux, rot, rot1, tdn, bandZ, turnAt, delayC, delayDX, px]
  all_goals (repeat' constructor)
  all_goals ring

/-! ### The closed-form counters -/

/-- The chains that carry counters in PROGRAM4. -/
def chains : List ℕ := [0, 1, 3]

/-- **The solved counters** of chain `k` at widths `(w, wh)` (margin-17
route): chain 0 `[2h+1−R, 2]`, chain 1 `[h−R+1, h+4, 2]`,
chain 3 `[h−R+3, 3, 3, h+15, 2]`. -/
def counters (n w wh : ℕ) : ℕ → List ℕ
  | 0 => [2 * height n w wh + 1 - passRows n, 2]
  | 1 => [height n w wh - passRows n + 1, height n w wh + 4, 2]
  | _ => [height n w wh - passRows n + 3, 3, 3, height n w wh + 15, 2]

/-- The largest stored counter over all chains. -/
def maxCounter (n w wh : ℕ) : ℕ :=
  ((chains.map (counters n w wh)).flatten).foldr max 0

/-- The largest counter is chain 0's first one, `2h + 1 − R`. -/
theorem maxCounter_eq (n w wh : ℕ) :
    maxCounter n w wh = 2 * height n w wh + 1 - passRows n := by
  have := passRows_add_le_height n w wh
  simp only [maxCounter, chains, counters, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.cons_append, List.nil_append, List.append_nil, List.foldr_cons,
    List.foldr_nil]
  omega

section Ports

variable (n w wh : ℕ)

/-- The integer parameters of the port equations at widths `(w, wh)`. -/
local notation "Lz" => ((wordLength n w wh : ℕ) : ℤ)
local notation "az" => ((radius n w wh : ℕ) : ℤ)
local notation "cz" => ((pitch n w wh : ℕ) : ℤ)
local notation "Rz" => ((passRows n : ℕ) : ℤ)
local notation "hz" => ((height n w wh : ℕ) : ℤ)

/-- **Chain 0's port equation has the unique solution `m₀ = 2h + 1 − R`**
(Python pins the last counter to 2 and solves the y-equation). -/
theorem port_chain0_iff (m0 : ℤ) :
    (land Lz az Rz 0 [m0, 2]).map lift = some (want Lz az cz 0) ↔ m0 = 2 * hz + 1 - Rz := by
  have ha := radius_eq n w wh
  have hc := pitch_eq n w wh
  rw [land_chain0]
  simp only [Option.map_some, lift, want, Option.some.injEq, Prod.mk.injEq, true_and,
    and_true, zero_add, px]
  zify at ha hc
  omega

/-- **Chain 1's port equations have the unique solution `m₀ = h − R + 1`,
`m₁ = h + 4`** (last counter pinned to 2; the margin-17 repair moves both
solved counters up by `1` from the `px = −32L` route's `m₀ = h − R`,
`m₁ = h + 3`). -/
theorem port_chain1_iff (m0 m1 : ℤ) :
    (land Lz az Rz 1 [m0, m1, 2]).map lift = some (want Lz az cz 1) ↔
      m0 = hz - Rz + 1 ∧ m1 = hz + 4 := by
  have ha := radius_eq n w wh
  have hc := pitch_eq n w wh
  rw [land_chain1]
  simp only [Option.map_some, lift, want, Option.some.injEq, Prod.mk.injEq, and_true,
    zero_add, px]
  zify at ha hc
  omega

/-- **Chain 3's port equations have the unique solution `m₂ = 3`, `m₃ = h + 15`**
once the pins are applied (first counter three more than chain 1's `m₀`,
second counter 3, last counter 2). The margin-17 repair changes the solved
`m₂` from `1` to `3` and `m₃` from `h + 16` to `h + 15`. -/
theorem port_chain3_iff (m2 m3 : ℤ) :
    (land Lz az Rz 3 [hz - Rz + 3, 3, m2, m3, 2]).map lift = some (want Lz az cz 3) ↔
      m2 = 3 ∧ m3 = hz + 15 := by
  have ha := radius_eq n w wh
  have hc := pitch_eq n w wh
  rw [land_chain3]
  simp only [Option.map_some, lift, want, Option.some.injEq, Prod.mk.injEq, and_true,
    zero_add, px]
  zify at ha hc
  omega

/-- **Every chain of `counters` lands on its port**, at every width pair: the
closed-form counters are the solver's counters. -/
theorem counters_land (k : ℕ) (hk : k ∈ chains) :
    (land Lz az Rz k ((counters n w wh k).map (fun m : ℕ => (m : ℤ)))).map lift =
      some (want Lz az cz k) := by
  have hR := passRows_add_le_height n w wh
  simp only [chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · simp only [counters, List.map, Nat.cast_ofNat]
    rw [port_chain0_iff]; push_cast [show passRows n ≤ 2 * height n w wh + 1 by omega]; ring
  · simp only [counters, List.map, Nat.cast_ofNat]
    rw [port_chain1_iff]; push_cast [show passRows n ≤ height n w wh by omega]
    exact ⟨by ring, by ring⟩
  · simp only [counters, List.map, Nat.cast_ofNat]
    have e : (((height n w wh - passRows n + 3 : ℕ)) : ℤ) = hz - Rz + 3 := by
      push_cast [show passRows n ≤ height n w wh by omega]; ring
    rw [e, port_chain3_iff]; push_cast; norm_num

end Ports

/-! ## The width fixed point -/

/-- Componentwise order on width pairs. -/
def Le2 (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

/-- The width map of `gate1_census.fixed`: the bit lengths (at least 1) of the
largest stored counter and of the radius counter `h`. -/
def widthStep (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (max 1 (Nat.size (maxCounter n p.1 p.2)), max 1 (Nat.size (height n p.1 p.2)))

/-- The trial width `W(n) = 20 + 2·⌈log₂(n+1)⌉` of R5 §6.2. -/
def trialWidth (n : ℕ) : ℕ := 20 + 2 * Nat.size n

/-- **The widths**: `2W(n)` iterations of the width map from `(1,1)`; by
`widths_fixed` and `widths_least` this is the least fixed pair above `(1,1)`,
i.e. what `gate1_census.fixed` returns. -/
def widths (n : ℕ) : ℕ × ℕ := (widthStep n)^[2 * trialWidth n] (1, 1)

/-- **The R5 word length** `L(n)` at the fixed widths. -/
def wordLengthR5 (n : ℕ) : ℕ := wordLength n (widths n).1 (widths n).2

/-- The R5 radius `a(n)` at the fixed widths. -/
def radiusR5 (n : ℕ) : ℕ := radius n (widths n).1 (widths n).2

/-- The R5 Q6 height `h(n)` at the fixed widths. -/
def heightR5 (n : ℕ) : ℕ := height n (widths n).1 (widths n).2

/-- **The R5 block side `c(n)`** at the fixed widths. -/
def scaleR5 (n : ℕ) : ℕ := pitch n (widths n).1 (widths n).2

theorem height_mono (n : ℕ) {w wh w' wh' : ℕ} (h1 : w ≤ w') (h2 : wh ≤ wh') :
    height n w wh ≤ height n w' wh' := by
  have hL : wordLength n w wh ≤ wordLength n w' wh' := by
    rw [wordLength_eq n w wh, wordLength_eq n w' wh']; omega
  have := roundUp17_mono 6 (by norm_num)
    (show 32 * wordLength n w wh + 17 * passRows n + 320 ≤
      32 * wordLength n w' wh' + 17 * passRows n + 320 by omega)
  unfold height radius; omega

/-- The width map is monotone. -/
theorem widthStep_mono (n : ℕ) {p q : ℕ × ℕ} (h : Le2 p q) :
    Le2 (widthStep n p) (widthStep n q) := by
  have hh := height_mono n h.1 h.2
  have hm : maxCounter n p.1 p.2 ≤ maxCounter n q.1 q.2 := by
    rw [maxCounter_eq, maxCounter_eq]; omega
  exact ⟨max_le_max le_rfl (Nat.size_le_size hm), max_le_max le_rfl (Nat.size_le_size hh)⟩

/-- At the trial widths the pitch is below `2^(W−1)`, for every `n`:
`c(n, W, W) ≤ 275264·t² < 2^19·t²` with `t = 2^{size n} > n`. -/
theorem pitch_trial_lt (n : ℕ) :
    pitch n (trialWidth n) (trialWidth n) < 2 ^ (19 + 2 * Nat.size n) := by
  have hc := (pitch_affine n (trialWidth n) (trialWidth n)).2.1
  set s := Nat.size n with hs
  set t := 2 ^ s with ht
  have hnt : n < t := Nat.lt_size_self n
  have hst : s < t := Nat.lt_two_pow_self
  have ht1 : 1 ≤ t := Nat.one_le_two_pow
  have hL : wordLength n (trialWidth n) (trialWidth n) = 24 * n ^ 2 + 30 * n + 3853 + 372 * s := by
    unfold wordLength trialWidth; rw [← hs]; ring
  have hpow : 2 ^ (19 + 2 * s) = 524288 * (t * t) := by
    rw [ht, show 19 + 2 * s = 19 + (s + s) by ring, pow_add, pow_add]; norm_num
  rw [hpow]
  unfold passRows at hc
  rw [hL] at hc
  nlinarith

/-- The width map sends pairs below `(W, W)` to pairs below `(W, W)`. -/
theorem widthStep_le_trial (n : ℕ) {p : ℕ × ℕ} (h : Le2 p (trialWidth n, trialWidth n)) :
    Le2 (widthStep n p) (trialWidth n, trialWidth n) := by
  have hc := pitch_trial_lt n
  have hp : pitch n p.1 p.2 ≤ pitch n (trialWidth n) (trialWidth n) := by
    have := height_mono n (show p.1 ≤ trialWidth n from h.1) (show p.2 ≤ trialWidth n from h.2)
    rw [pitch_eq, pitch_eq]; omega
  have hmc : maxCounter n p.1 p.2 < pitch n p.1 p.2 := by
    rw [maxCounter_eq, pitch_eq]; omega
  have hhc : height n p.1 p.2 < pitch n p.1 p.2 := by rw [pitch_eq]; omega
  have hW : 19 + 2 * Nat.size n ≤ trialWidth n := by unfold trialWidth; omega
  have key : ∀ v, v < pitch n p.1 p.2 → Nat.size v ≤ trialWidth n := fun v hv =>
    (Nat.size_le.2 (lt_of_lt_of_le (lt_of_lt_of_le hv hp) (lt_of_lt_of_le hc
      (Nat.pow_le_pow_right (by norm_num) hW)).le))
  refine ⟨max_le (by unfold trialWidth; omega) (key _ hmc),
    max_le (by unfold trialWidth; omega) (key _ hhc)⟩

section Iteration

variable (n : ℕ)

/-- The `k`-th width iterate. -/
local notation "X" k => (widthStep n)^[k] (1, 1)

theorem iterate_succ_eq (k : ℕ) : (X (k + 1)) = widthStep n (X k) :=
  Function.iterate_succ_apply' _ _ _

/-- The iterates increase. -/
theorem iterate_le_succ (k : ℕ) : Le2 (X k) (X (k + 1)) := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id, zero_add, Function.iterate_one, widthStep]
      exact ⟨le_max_left _ _, le_max_left _ _⟩
  | succ k ih =>
      have := widthStep_mono n ih
      rwa [← iterate_succ_eq, ← iterate_succ_eq] at this

/-- The iterates stay below the trial widths. -/
theorem iterate_le_trial (k : ℕ) : Le2 (X k) (trialWidth n, trialWidth n) := by
  induction k with
  | zero =>
      show Le2 (1, 1) (trialWidth n, trialWidth n)
      exact ⟨by unfold trialWidth; omega, by unfold trialWidth; omega⟩
  | succ k ih => rw [iterate_succ_eq]; exact widthStep_le_trial n ih

/-- The iterates stay below every fixed pair above `(1,1)`. -/
theorem iterate_le_fixed (q : ℕ × ℕ) (hq1 : 1 ≤ q.1) (hq2 : 1 ≤ q.2)
    (hq : widthStep n q = q) (k : ℕ) : Le2 (X k) q := by
  induction k with
  | zero => exact ⟨hq1, hq2⟩
  | succ k ih => rw [iterate_succ_eq, ← hq]; exact widthStep_mono n ih

/-- Either a repeat has occurred by step `k`, or the width sum has grown by `k`. -/
theorem repeat_or_grow (k : ℕ) :
    (∃ j ≤ k, (X j) = (X (j + 1))) ∨ k + 2 ≤ (X k).1 + (X k).2 := by
  induction k with
  | zero => right; simp
  | succ k ih =>
      rcases ih with ⟨j, hj, e⟩ | hg
      · exact Or.inl ⟨j, by omega, e⟩
      · by_cases e : (X k) = (X (k + 1))
        · exact Or.inl ⟨k, by omega, e⟩
        · right
          have hle := iterate_le_succ n k
          unfold Le2 at hle
          have : (X k).1 ≠ (X (k + 1)).1 ∨ (X k).2 ≠ (X (k + 1)).2 := by
            by_contra hc; push Not at hc; exact e (Prod.ext hc.1 hc.2)
          omega

/-- After a repeat the iterates are constant. -/
theorem iterate_const_of_repeat {j : ℕ} (e : (X j) = (X (j + 1))) :
    ∀ m, j ≤ m → (X m) = (X j) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [iterate_succ_eq, ih, ← iterate_succ_eq, ← e]

end Iteration

/-- **The widths are a fixed pair of the width map.** -/
theorem widths_fixed (n : ℕ) : widthStep n (widths n) = widths n := by
  have hW : 1 ≤ trialWidth n := by unfold trialWidth; omega
  obtain ⟨j, hj, e⟩ : ∃ j ≤ 2 * trialWidth n - 1,
      ((widthStep n)^[j] (1, 1)) = ((widthStep n)^[j + 1] (1, 1)) := by
    rcases repeat_or_grow n (2 * trialWidth n - 1) with h | h
    · exact h
    · have := iterate_le_trial n (2 * trialWidth n - 1)
      exact absurd h (by unfold Le2 at this; omega)
  have h1 := iterate_const_of_repeat n e (2 * trialWidth n) (by omega)
  have h2 := iterate_const_of_repeat n e (2 * trialWidth n + 1) (by omega)
  unfold widths
  rw [← iterate_succ_eq, h1, h2]

/-- **The widths are the least fixed pair above `(1,1)`.** -/
theorem widths_least (n : ℕ) (q : ℕ × ℕ) (hq1 : 1 ≤ q.1) (hq2 : 1 ≤ q.2)
    (hq : widthStep n q = q) : Le2 (widths n) q :=
  iterate_le_fixed n q hq1 hq2 hq _

/-- **The widths are at most the trial width `W(n) = 20 + 2·size n`.** -/
theorem widths_le_trial (n : ℕ) : Le2 (widths n) (trialWidth n, trialWidth n) :=
  iterate_le_trial n _

/-- **Self-consistency of the widths**: the stored-counter width is exactly the
bit length of the largest solved counter and the radius-counter width that of
`h(n)` (each at least 1). -/
theorem widths_spec (n : ℕ) :
    (widths n).1 = max 1 (Nat.size (maxCounter n (widths n).1 (widths n).2)) ∧
    (widths n).2 = max 1 (Nat.size (heightR5 n)) := by
  have := widths_fixed n
  unfold widthStep at this
  exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

/-! ## The scale -/

/-- **Closed form of the R5 block side.**  At the fixed widths,
`a(n) = 17h(n) + 57`, `c(n) = 34h(n) + 340`, and `c(n) = 64L(n) + 34(n+14) + δ`
with `866 ≤ δ ≤ 898`; in particular `c(n) ≤ 65L(n) + 1374`. -/
theorem scaleR5_closed_form (n : ℕ) :
    radiusR5 n = 17 * heightR5 n + 57 ∧ scaleR5 n = 34 * heightR5 n + 340 ∧
    64 * wordLengthR5 n + 34 * (n + 14) + 866 ≤ scaleR5 n ∧
    scaleR5 n ≤ 64 * wordLengthR5 n + 34 * (n + 14) + 898 ∧
    scaleR5 n ≤ 65 * wordLengthR5 n + 1374 :=
  ⟨radius_eq _ _ _, pitch_eq _ _ _, (pitch_affine _ _ _).1, (pitch_affine _ _ _).2.1,
    (pitch_affine _ _ _).2.2⟩

/-- The R5 word at the trial widths: `L(n, W, W) ≤ 4279·n²` for `n ≥ 1`. -/
theorem wordLength_trial_le (n : ℕ) (hn : 1 ≤ n) :
    wordLength n (trialWidth n) (trialWidth n) ≤ 4279 * n ^ 2 := by
  have hs : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  unfold wordLength trialWidth
  nlinarith

/-- **P14 on the R5 candidate: `c(n) ≤ 275264·n²` for every `n ≥ 1`.**
The widths are at most `W(n)`, the pitch is monotone in the widths, and at
`W(n)` the word is `≤ 4279n²`, so `c ≤ 64·4279n² + 34(n+14) + 898 ≤ 275264n²`. -/
theorem scaleR5_le_sq (n : ℕ) (hn : 1 ≤ n) : scaleR5 n ≤ 275264 * n ^ 2 := by
  have hW := widths_le_trial n
  have hh := height_mono n (show (widths n).1 ≤ trialWidth n from hW.1)
    (show (widths n).2 ≤ trialWidth n from hW.2)
  have hL := wordLength_trial_le n hn
  have hc := (pitch_affine n (trialWidth n) (trialWidth n)).2.1
  have hp : scaleR5 n ≤ pitch n (trialWidth n) (trialWidth n) := by
    unfold scaleR5; rw [pitch_eq, pitch_eq]; omega
  unfold passRows at hc
  nlinarith

/-- The stored counters of the fixed widths land on their ports (every chain). -/
theorem scaleR5_ports (n k : ℕ) (hk : k ∈ chains) :
    (land (wordLengthR5 n : ℤ) (radiusR5 n : ℤ) (passRows n : ℤ) k
        ((counters n (widths n).1 (widths n).2 k).map (fun m : ℕ => (m : ℤ)))).map lift =
      some (want (wordLengthR5 n : ℤ) (radiusR5 n : ℤ) (scaleR5 n : ℤ) k) :=
  counters_land n _ _ k hk

/-! ## Connection with the abstract core `ScaleArithmetic` -/


/-- The counter-free part of the R5 word, `24n² + 30n + 133`. -/
def counterFreeSymbols (n : ℕ) : ℕ := wordLength n 0 0

/-! ## Agreement with `scale_bound.json` / `gate1_census.json` -/

/-- `n = 1`: widths `(14, 13)`, `L = 2785`, `a = 89698`, `c = 179622`,
`h = 5273` (as in `gate1_census.json`, unaffected by the margin), and
`c ≤ 275264`. The port counters are the margin-17 route's, matching
`G1/shift-layout.json`'s `n = 1` case, not `gate1_census.json`'s
unrepaired `px = −32L` counters. -/
theorem check_n1 :
    widths 1 = (14, 13) ∧ wordLengthR5 1 = 2785 ∧ radiusR5 1 = 89698 ∧
    scaleR5 1 = 179622 ∧ heightR5 1 = 5273 ∧
    counters 1 14 13 0 = [10532, 2] ∧ counters 1 14 13 1 = [5259, 5277, 2] ∧
    counters 1 14 13 3 = [5261, 3, 3, 5288, 2] ∧ maxCounter 1 14 13 = 10532 := by
  decide +kernel

/-- **Cross-check against `G1/shift_layout.py`'s executed `solve(1)`**
(`shift-layout.json`'s `n = 1` case): `land` (pre-lift, so `z = 0`) at the
`n = 1` closed-form parameters and counters reproduces Python's exact
`rotation = 0` port landings for every chain,
`{0: [-89138, 89926, 0], 1: [89926, 89138, 0], 3: [-89926, -89138, 0]}`
(`px = -89137 = px 2785`). This is an independent execution check of the
margin-17 route walker, not a transcription of the closed forms above. -/
theorem land_matches_shift_layout_n1 :
    land 2785 89698 15 0 [10532, 2] = some (-89138, 89926, 0) ∧
    land 2785 89698 15 1 [5259, 5277, 2] = some (89926, 89138, 0) ∧
    land 2785 89698 15 3 [5261, 3, 3, 5288, 2] = some (-89926, -89138, 0) := by
  decide +kernel

/-- `n = 2`: widths `(14, 13)`, `L = 2887`, `c = 186184`, `h = 5466`. -/
theorem check_n2 :
    widths 2 = (14, 13) ∧ wordLengthR5 2 = 2887 ∧ radiusR5 2 = 92979 ∧
    scaleR5 2 = 186184 ∧ heightR5 2 = 5466 ∧ maxCounter 2 14 13 = 10917 := by
  decide +kernel

/-- `n = 3`: widths `(14, 13)`, `L = 3037`, `c = 195840`, `h = 5750`. -/
theorem check_n3 :
    widths 3 = (14, 13) ∧ wordLengthR5 3 = 3037 ∧ radiusR5 3 = 97807 ∧
    scaleR5 3 = 195840 ∧ heightR5 3 = 5750 ∧ maxCounter 3 14 13 = 11484 := by
  decide +kernel

/-- `n = 64`: widths `(19, 18)`, `L = 103885`, `c = 6652168`, `h = 195642`. -/
theorem check_n64 :
    widths 64 = (19, 18) ∧ wordLengthR5 64 = 103885 ∧ radiusR5 64 = 3325971 ∧
    scaleR5 64 = 6652168 ∧ heightR5 64 = 195642 ∧ maxCounter 64 19 18 = 391207 := by
  decide +kernel

end ScaleR5
end Round3
end Section4
end Tile

#print axioms Tile.Section4.Round3.ScaleR5.scaleR5_le_sq
#print axioms Tile.Section4.Round3.ScaleR5.scaleR5_closed_form
#print axioms Tile.Section4.Round3.ScaleR5.scaleR5_ports
#print axioms Tile.Section4.Round3.ScaleR5.port_chain0_iff
#print axioms Tile.Section4.Round3.ScaleR5.port_chain1_iff
#print axioms Tile.Section4.Round3.ScaleR5.port_chain3_iff
#print axioms Tile.Section4.Round3.ScaleR5.widths_fixed
#print axioms Tile.Section4.Round3.ScaleR5.widths_least
#print axioms Tile.Section4.Round3.ScaleR5.widths_spec
#print axioms Tile.Section4.Round3.ScaleR5.check_n1
#print axioms Tile.Section4.Round3.ScaleR5.check_n64
#print axioms Tile.Section4.Round3.ScaleR5.radius_slack_bounds
#print axioms Tile.Section4.Round3.ScaleR5.land_matches_shift_layout_n1
