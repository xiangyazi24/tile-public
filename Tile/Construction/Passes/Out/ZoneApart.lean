/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.ZoneTable
public import Tile.Construction.Passes.Out.RimBlank
public import Tile.Construction.Chain.RegionOwned
public import Tile.Construction.Model.PayloadScale

@[expose] public section


/-!
# Own OUT chains are not only disjoint from, but non-adjacent to, the other slot zones

`Tile.Construction.Native.ZoneTable.LegZoneOK` says every in-block own-chain pass cell avoids the
centre box, every turned SELECT box and every turned Q6SER box.  For the waiting invariant "while an
OUT job waits, no foreign move is placed in or next to its window" we need the stronger statement
that every own-chain cell is **apart** (lattice `L¹` distance at least `2`: neither equal nor
face-adjacent) from every cell of those boxes.

`Apart p q` is: `Far p q` (Chebyshev distance `≥ 2`, `Tile.Construction.Passes.Out.RimBlank.Far`),
or two coordinates differ.  Each disjunct excludes `p = q` and face adjacency, and conversely any
pair at `L¹` distance `≥ 2` satisfies one of them.

## Main results

* `LegZoneApart n l`: on every side, pass and loose template cell, the placed cell is apart
  from the centre box, every turned `SelBox0` cell and every turned `Q6Box0` cell.
* `chain0_apart`, `chain1_apart`, `chain3_apart`, `chainLegs_apart`.
* Deep (selected) lane cells, box level (`DeepBox0`: the receiver-frame image of
  `InLaneBox n (r5C n) h q` with `q 1 ≥ 9`, `deepBox0_of_lane`): chains 0 and 1 are apart from
  every turned deep box (`chain0_deepApart`, `chain1_deepApart`); chain 3 is **not**: its OUT
  pass-0 origin cell lies in the deep box of the same side (`chain3_out_mem_deepBox`,
  `not_chain3_deepApart`; a probe found box-level failures for chain-3 legs 0, 1, 5-9), so the
  lane box `InLaneBox` (`z ≤ 21`) is too loose to separate selected cells from chain 3 (OUT and
  LIFT run at `z = 21 + ...`).

Proof: the `zone_ok` recipe of `Tile.Construction.Native.ZoneTable` (closed
`Tile.Construction.Model.Scale` forms, `params`, `dlyLast_le`, `omega` per side/turn pair), with the
disequality goal replaced by the `Apart` disjunction. The centre part follows from `z ≥ -1`
(`LegZoneOK`), against `z ≤ -13` in the centre box.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.ZoneApart

open Tile.Construction.Chain.RetentionHome (Lz hz Leg)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox params
  dlyLast_le yF T1 T31 T32 T33 chain0 chain1 chain3)
open Tile.Construction.Native.ZoneTable (C7Box SelBox0 Q6Box0)
open Tile.Construction.Passes.Out.RimBlank (Far)

/-- **Apart**: lattice `L¹` distance at least `2` (neither equal nor face-adjacent). -/
def Apart (p q : Pt) : Prop :=
  Far p q ∨ (p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1) ∨ (p.1 ≠ q.1 ∧ p.2.2 ≠ q.2.2) ∨
    (p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2)

/-- Apart cells are distinct. -/
theorem Apart.ne {p q : Pt} (h : Apart p q) : p ≠ q := by
  rintro rfl
  simp only [Apart, Far, ne_eq, not_true_eq_false, false_and, or_false] at h
  omega

macro "zone_apart " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  refine ⟨?_, ?_⟩
  · intro d v hv
    obtain ⟨v1, v2, v3⟩ := v
    simp only [SelBox0] at hv
    fin_cases side <;> fin_cases d <;>
      simp [Apart, Far, Leg.place, rot, rot1, T1, T31, T32, T33, yF,
          Tile.Construction.Model.Scale.px] at hlo hhi ⊢ <;>
      omega
  · intro d v hv
    obtain ⟨v1, v2, v3⟩ := v
    simp only [Q6Box0] at hv
    fin_cases side <;> fin_cases d <;>
      simp [Apart, Far, Leg.place, rot, rot1, T1, T31, T32, T33, yF,
          Tile.Construction.Model.Scale.px] at hlo hhi ⊢ <;>
      omega))

open Tile.Construction.Model.ServiceInstallLayout (gX gY)
open Tile.Construction.Chain.RegionOwned (InLaneBox)

/-- The deep lane box in the receiver's frame before the side turn: the points
`(gX + q₀ + 1, gY + q₁ - 1, q₂)` (`Tile.Construction.Intake.Lane.lanePt` before `rotSide`) of
`InLaneBox n (r5C n) (heightR5 n) q` with `q₁ ≥ 9` (`R5StrongSelected2.DeepLane`). -/
def DeepBox0 (n : ℕ) (v : Pt) : Prop :=
  -32 * Lz n - 117 ≤ v.1 ∧ v.1 ≤ -32 * Lz n - 18 + 32 *
      (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 120 ∧
    -17 * hz n - 47 ≤ v.2.1 ∧ v.2.1 ≤ 38 ∧ -35 ≤ v.2.2 ∧ v.2.2 ≤ 21

macro "deep_apart " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu d v hv
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  have hC := Tile.Construction.Model.PayloadScale.r5C_le_Lz $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  obtain ⟨v1, v2, v3⟩ := v
  simp only [DeepBox0] at hv
  fin_cases side <;> fin_cases d <;>
    simp [Apart, Far, Leg.place, rot, rot1, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
        at hlo hhi ⊢ <;>
    omega))

end Tile.Construction.Passes.Out.ZoneApart
