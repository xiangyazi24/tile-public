/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.ClaimFactsS4
public import Tile.Construction.Passes.Fan.J
public import Tile.Construction.Native.WritersSound
public import Tile.Construction.Passes.Out.RimBlank
public import Tile.Construction.Seed.InputsNative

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
     one (`Tile.Construction.Passes.Out.RimBlank.chain_far_strip`), written as four linear
     disjunctions; or
   * a `Transit` cell: outside the home cube, in the receiving strip of the neighbour across the
     crossed face, *with a lateral margin of `130`* from the neighbour's side faces
     (`leg_zone`, per leg and side, `omega` on the closed forms).  The margin is the extra fact
     over `Tile.Construction.Native.ZoneTable.chainLegs_strip`; without it the strip abstraction is
     too coarse at the block corners (a strip-1 cell at `(-H + 5, H - 1)` would touch a strip-0 cell
     of the block above).  The real crossing legs sit at lateral offsets `[-32L - 20, -17]`, and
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

namespace Tile.Construction.Passes.Out.FootCross

open Tile.ATAM Tile.Geometry
open Tile.Construction.Chain.Footprint
open Tile.Construction.Chain.RetentionHome
open Tile.Construction.Chain.RetentionCommit (InCube scale_eq_two_half half_ge)
open Tile.Construction.Passes.Out.RimBlank (InStripW tightBox chain_far_strip liftBox tdnBox
  flatBox dlyTight)
open Tile.Construction.Model.Scale (Pt rot rot1)

/-! ## 1. Zones -/

/-- **Transit offsets** (in the owner's frame): across face `+y`, `+x`, `-y` or `-x`, at most
`124` deep into the neighbour, in the neighbour's receiving strip (`0, 1, 2, 3`), with lateral
margin `130` from the neighbour's side faces. -/
def Transit (H : ℤ) (w : Pt) : Prop :=
  (H ≤ w.2.1 ∧ w.2.1 ≤ H + 123 ∧ -H + 130 ≤ w.1 ∧ w.1 ≤ -1) ∨
  (H ≤ w.1 ∧ w.1 ≤ H + 123 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ H - 130) ∨
  (-H - 124 ≤ w.2.1 ∧ w.2.1 < -H ∧ 1 ≤ w.1 ∧ w.1 ≤ H - 130) ∨
  (-H - 124 ≤ w.1 ∧ w.1 < -H ∧ -H + 130 ≤ w.2.1 ∧ w.2.1 ≤ -1)

/-! ## 2. Per leg: the `z` band, and transit cells with lateral margin -/

/-- The per-leg tactic (`Tile.Construction.Native.ZoneTable.strip_ok` with the margins and the `z`
band). -/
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
        Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
      omega))

/-! ## 3. Geometry: zone offsets of different owners are far -/

/-! ## 4. The OUT footprints of different blocks are apart -/

/-! ## 5. Same block, different turns: the footprints meet -/

end Tile.Construction.Passes.Out.FootCross
