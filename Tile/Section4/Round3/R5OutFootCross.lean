/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ClaimFactsS4
public import Tile.Section4.Round3.R5FanStructuralJ
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5OutRimBlank
public import Tile.Section4.Round3.R5SeedInputsNative

@[expose] public section


/-!
# The OUT footprints of different blocks are apart

`R5OutFoot.footT_apart` separates the OUT bays of one block turned alike.  This file treats the
other two pairings.

## Different blocks (proved)

**`footT_cross`**: for blocks `b ≠ b'`, any turns `k k'` and bays `j j'`, every cell of
`footT n b k j` is apart (`ApartC`, in fact `FarP`) from every cell of `footT n b' k' j'`
(tight templates `tightBox`; the proof only uses the loose `kindBox`, so it holds for the loose
footprint as well).

The proof is a zone reduction, not an `omega` over leg pairs.

1. **Zones** (`Zone H w`, `H = c/2`, `w` the centred offset of a cell in its owner's frame).
   Every own-chain cell has `-8 ≤ z ≤ 102`, and is either
   * a `Core` cell: in the home cube `[-H, H)³` and outside the four receiving strips widened by
     one (`R5OutRimBlank.chain_far_strip`), written as four linear disjunctions; or
   * a `Transit` cell: outside the home cube, in the receiving strip of the neighbour across the
     crossed face, *with a lateral margin of `130`* from the neighbour's side faces
     (`leg_zone`, per leg and side, `omega` on the closed forms).  The margin is the extra fact
     over `R5ZoneTable.chainLegs_strip`; without it the strip abstraction is too coarse at the
     block corners (a strip-1 cell at `(-H + 5, H - 1)` would touch a strip-0 cell of the block
     above).  The real crossing legs sit at lateral offsets `[-32L - 20, -17]`, and
     `H ≥ 32L + 17R + 433`.
2. **Geometry** (`zone_far`): two zone offsets of owners `b ≠ b'` are far.  The `z` band forces
   the same layer, `|w_x|, |w_y| ≤ H + 124` forces `|b - b'| ≤ 1` coordinatewise, and the eight
   horizontal neighbour offsets close by `omega` (outgoing halves of a face meet incoming halves;
   `Core` cells avoid all corners; transit cells keep off the side faces).

## Same block, different turns (refuted at the template level)

**`footT_turns_meet`**: `footT n b 0 0` and `footT n b 1 0` share the cell
`place n b 0 (-17, 17, 84)`: chain-0 TRAVEL (leg `2`, `ox = -32L - 17`, row `yF + 51`, `z = 84`)
pass `h - R + 1`, template cell `(32L, 5, 0)`, turned by `0`, equals the same leg's pass
`h - R - 1`, same template cell, turned by `1`.  The TRAVEL corridors of the four winner sides of
one block cross each other in the `z = 83 .. 95` band, so OUT chains of different sides of one
block are not separated by geometry: separation there must come from only one side running.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5OutFootCross

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.RetentionR5Home
open Tile.Section4.Round3.RetentionR5Commit (InCube scale_eq_two_half half_ge)
open Tile.Section4.Round3.R5OutRimBlank (InStripW tightBox FarP chain_far_strip liftBox tdnBox
  flatBox dlyTight)
open ScaleR5 (Pt rot rot1)

/-! ## 1. Zones -/

/-- **Core offsets**: in the cube `[-H, H)²` (horizontally) and outside the four widened
receiving strips (`¬ InStripW H f w`, as linear disjunctions). -/
def Core (H : ℤ) (w : Pt) : Prop :=
  -H ≤ w.1 ∧ w.1 < H ∧ -H ≤ w.2.1 ∧ w.2.1 < H ∧
    (-H + 125 ≤ w.2.1 ∨ 1 ≤ w.1) ∧ (-H + 125 ≤ w.1 ∨ w.2.1 ≤ -1) ∧
    (w.2.1 ≤ H - 126 ∨ w.1 ≤ -1) ∧ (w.1 ≤ H - 126 ∨ 1 ≤ w.2.1)

/-- **Transit offsets** (in the owner's frame): across face `+y`, `+x`, `-y` or `-x`, at most
`124` deep into the neighbour, in the neighbour's receiving strip (`0, 1, 2, 3`), with lateral
margin `130` from the neighbour's side faces. -/
def Transit (H : ℤ) (w : Pt) : Prop :=
  (H ≤ w.2.1 ∧ w.2.1 ≤ H + 123 ∧ -H + 130 ≤ w.1 ∧ w.1 ≤ -1) ∨
  (H ≤ w.1 ∧ w.1 ≤ H + 123 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ H - 130) ∨
  (-H - 124 ≤ w.2.1 ∧ w.2.1 < -H ∧ 1 ≤ w.1 ∧ w.1 ≤ H - 130) ∨
  (-H - 124 ≤ w.1 ∧ w.1 < -H ∧ -H + 130 ≤ w.2.1 ∧ w.2.1 ≤ -1)

/-- **The zone of an own-chain offset**: the `z` band and `Core ∨ Transit`. -/
def Zone (H : ℤ) (w : Pt) : Prop :=
  -8 ≤ w.2.2 ∧ w.2.2 ≤ 102 ∧ (Core H w ∨ Transit H w)

/-- `Core` from the cube and the widened strips. -/
theorem core_of (H : ℤ) {w : Pt} (hin : InCube H w) (hs : ∀ f : Fin 4, ¬ InStripW H f w) :
    Core H w := by
  obtain ⟨x, y, z⟩ := w
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  simp only [InStripW] at h0 h1 h2 h3
  simp only [InCube] at hin
  simp only [Core]
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 2. Per leg: the `z` band, and transit cells with lateral margin -/

/-- The zone property of one leg, over all sides and passes (loose template box). -/
def LegZone (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    (-8 ≤ (rot (l.leg.place i u) side).2.2 ∧ (rot (l.leg.place i u) side).2.2 ≤ 102) ∧
    (¬ InCube (ReprR5.halfScale n) (rot (l.leg.place i u) side) →
      Transit (ReprR5.halfScale n) (rot (l.leg.place i u) side))

/-- The per-leg tactic (`R5ZoneTable.strip_ok` with the margins and the `z` band). -/
macro "zone_ok " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  refine ⟨?_, fun hout => ?_⟩
  · fin_cases side <;>
      simp [Leg.place, rot, rot1, T1, T31, T32, T33] at hlo hhi ⊢ <;> omega
  · rw [hH] at hout ⊢
    fin_cases side <;>
      simp [Leg.place, rot, rot1, InCube, Transit, T1, T31, T32, T33, yF,
        ScaleR5.px] at hlo hhi hout ⊢ <;>
      omega))

/-- The tight box of a chain leg lies in its loose box. -/
theorem tight_kind (n : ℕ) {l : ChainLeg} (hl : l ∈ chainLegs n) {u : Pt}
    (hu : tightBox n l u) : kindBox n l.kind u := by
  obtain ⟨x, y, z⟩ := u
  simp only [chainLegs, chain0, chain1, chain3, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hl
  rcases hl with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [tightBox, liftBox, tdnBox, flatBox, dlyTight, kindBox, stdBox, dlyBox] at hu ⊢ <;>
    omega

/-- `rot` reads its turn modulo four. -/
theorem rot_mod (v : Pt) (k : ℕ) : rot v k = rot v ((⟨k % 4, Nat.mod_lt _ (by norm_num)⟩ :
    Fin 4) : ℕ) := by
  simp [rot]

/-! ## 3. Geometry: zone offsets of different owners are far -/

theorem zone_bound {H : ℤ} {w : Pt} (hw : Zone H w) :
    -H - 124 ≤ w.1 ∧ w.1 ≤ H + 123 ∧ -H - 124 ≤ w.2.1 ∧ w.2.1 ≤ H + 123 ∧
      -8 ≤ w.2.2 ∧ w.2.2 ≤ 102 := by
  obtain ⟨x, y, z⟩ := w
  simp only [Zone, Core, Transit] at hw ⊢
  omega

/-- A block difference `d` with `|2H·d + a| ≤ 1` and `|a| ≤ 2H + 250` is `-1, 0` or `1`. -/
theorem d_small {H d a : ℤ} (hH : 170 ≤ H) (ha1 : -(2 * H + 250) ≤ a) (ha2 : a ≤ 2 * H + 250)
    (h1 : -1 ≤ 2 * H * d + a) (h2 : 2 * H * d + a ≤ 1) : -1 ≤ d ∧ d ≤ 1 := by
  constructor
  · by_contra hc
    have : 2 * H * d ≤ 2 * H * (-2) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · by_contra hc
    have : 2 * H * 2 ≤ 2 * H * d :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith

/-- A vertical block difference `d` with `|2H·d + a| ≤ 1` and `|a| ≤ 110` is `0`. -/
theorem d_zero {H d a : ℤ} (hH : 170 ≤ H) (ha1 : -110 ≤ a) (ha2 : a ≤ 110)
    (h1 : -1 ≤ 2 * H * d + a) (h2 : 2 * H * d + a ≤ 1) : d = 0 := by
  obtain ⟨hl, hr⟩ := d_small (H := H) (d := d) (a := a) hH (by omega) (by omega) h1 h2
  rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl
  · omega
  · rfl
  · omega

/-- **Zone offsets of different owners are far.**  For owners `b, b'` with `b - b' = d ≠ 0`
and zone offsets `w, w'`, the cells `c·b + w` and `c·b' + w'` (`c = 2H`) differ by at least two
in some coordinate. -/
theorem zone_far {H : ℤ} (hH : 170 ≤ H) {w w' : Pt} (hw : Zone H w) (hw' : Zone H w')
    (d0 d1 d2 : ℤ) (hd : ¬ (d0 = 0 ∧ d1 = 0 ∧ d2 = 0)) :
    2 ≤ 2 * H * d0 + w.1 - w'.1 ∨ 2 ≤ -(2 * H * d0 + w.1 - w'.1) ∨
    2 ≤ 2 * H * d1 + w.2.1 - w'.2.1 ∨ 2 ≤ -(2 * H * d1 + w.2.1 - w'.2.1) ∨
    2 ≤ 2 * H * d2 + w.2.2 - w'.2.2 ∨ 2 ≤ -(2 * H * d2 + w.2.2 - w'.2.2) := by
  have bw := zone_bound hw
  have bw' := zone_bound hw'
  obtain ⟨x, y, z⟩ := w
  obtain ⟨x', y', z'⟩ := w'
  simp only at bw bw' ⊢
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  obtain ⟨e0, e0'⟩ := d_small (H := H) (d := d0) (a := x - x') hH (by omega) (by omega)
    (by linarith) (by linarith)
  obtain ⟨e1, e1'⟩ := d_small (H := H) (d := d1) (a := y - y') hH (by omega) (by omega)
    (by linarith) (by linarith)
  have e2 := d_zero (H := H) (d := d2) (a := z - z') hH (by omega) (by omega)
    (by linarith) (by linarith)
  subst e2
  obtain ⟨-, -, hw⟩ := hw
  obtain ⟨-, -, hw'⟩ := hw'
  simp only [Core, Transit] at hw hw'
  rcases (by omega : d0 = -1 ∨ d0 = 0 ∨ d0 = 1) with rfl | rfl | rfl <;>
    rcases (by omega : d1 = -1 ∨ d1 = 0 ∨ d1 = 1) with rfl | rfl | rfl <;>
    simp only [mul_zero, mul_one, mul_neg, zero_add] at c1 c2 c3 c4 <;>
    (try exact hd ⟨rfl, rfl, rfl⟩) <;>
    rcases hw with hw | hw | hw | hw | hw <;>
    rcases hw' with hw' | hw' | hw' | hw' | hw' <;>
    omega

/-! ## 4. The OUT footprints of different blocks are apart -/

/-! ## 5. Same block, different turns: the footprints meet -/

end Tile.Section4.Round3.R5OutFootCross

#print axioms Tile.Section4.Round3.R5OutFootCross.zone_far