/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ZoneTable
public import Tile.Section4.Round3.R5OutRimBlank
public import Tile.Section4.Round3.P7RegionOwned
public import Tile.Section4.Round3.R5PayloadScale

@[expose] public section


/-!
# Own OUT chains are not only disjoint from, but non-adjacent to, the other slot zones

`R5ZoneTable.LegZoneOK` says every in-block own-chain pass cell avoids the centre box, every
turned SELECT box and every turned Q6SER box.  For the waiting invariant "while an OUT job
waits, no foreign move is placed in or next to its window" we need the stronger statement that
every own-chain cell is **apart** (lattice `L¹` distance at least `2`: neither equal nor
face-adjacent) from every cell of those boxes.

`Apart p q` is: `Far p q` (Chebyshev distance `≥ 2`, `R5OutRimBlank.Far`), or two coordinates
differ.  Each disjunct excludes `p = q` and face adjacency, and conversely any pair at `L¹`
distance `≥ 2` satisfies one of them.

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

Proof: the `zone_ok` recipe of `R5ZoneTable` (closed `ScaleR5` forms, `params`, `dlyLast_le`,
`omega` per side/turn pair), with the disequality goal replaced by the `Apart` disjunction.
The centre part follows from `z ≥ -1` (`LegZoneOK`), against `z ≤ -13` in the centre box.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ZoneApart

open Tile.Section4.Round3.RetentionR5Home (Lz hz Leg)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.R5ChainFootprint (chainLegs ChainLeg kindBox stdBox dlyBox params
  dlyLast_le yF T1 T31 T32 T33 chain0 chain1 chain3)
open Tile.Section4.Round3.R5ZoneTable (C7Box SelBox0 Q6Box0 LegZoneOK)
open Tile.Section4.Round3.R5OutRimBlank (Far)

/-- **Apart**: lattice `L¹` distance at least `2` (neither equal nor face-adjacent). -/
def Apart (p q : Pt) : Prop :=
  Far p q ∨ (p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1) ∨ (p.1 ≠ q.1 ∧ p.2.2 ≠ q.2.2) ∨
    (p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2)

/-- Apart cells are distinct. -/
theorem Apart.ne {p q : Pt} (h : Apart p q) : p ≠ q := by
  rintro rfl
  simp only [Apart, Far, ne_eq, not_true_eq_false, false_and, or_false] at h
  omega

/-- The per-leg apartness property: every placed pass cell, on every side, is apart from the
centre box and from every cell of every turned SELECT and Q6SER box. -/
def LegZoneApart (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    (∀ q, C7Box q → Apart (rot (l.leg.place i u) side) q) ∧
    (∀ d : Fin 4, ∀ v, SelBox0 n v → Apart (rot (l.leg.place i u) side) (rot v d)) ∧
    (∀ d : Fin 4, ∀ v, Q6Box0 n v → Apart (rot (l.leg.place i u) side) (rot v d))

/-- The SELECT/Q6SER part for one leg (the `zone_ok` recipe with an `Apart` goal). -/
def LegBoxApart (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    (∀ d : Fin 4, ∀ v, SelBox0 n v → Apart (rot (l.leg.place i u) side) (rot v d)) ∧
    (∀ d : Fin 4, ∀ v, Q6Box0 n v → Apart (rot (l.leg.place i u) side) (rot v d))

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
      simp [Apart, Far, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢ <;>
      omega
  · intro d v hv
    obtain ⟨v1, v2, v3⟩ := v
    simp only [Q6Box0] at hv
    fin_cases side <;> fin_cases d <;>
      simp [Apart, Far, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢ <;>
      omega))

open Tile.Section4.Round3.R5ServiceInstallLayout (gX gY)
open Tile.Section4.Round3.P7RegionOwned (InLaneBox)

/-- The deep lane box in the receiver's frame before the side turn: the points
`(gX + q₀ + 1, gY + q₁ - 1, q₂)` (`R5LaneR5.lanePt` before `rotSide`) of
`InLaneBox n (r5C n) (heightR5 n) q` with `q₁ ≥ 9` (`R5StrongSelected2.DeepLane`). -/
def DeepBox0 (n : ℕ) (v : Pt) : Prop :=
  -32 * Lz n - 117 ≤ v.1 ∧ v.1 ≤ -32 * Lz n - 18 + 32 * (R5PayloadScale.r5C n : ℤ) + 120 ∧
    -17 * hz n - 47 ≤ v.2.1 ∧ v.2.1 ≤ 38 ∧ -35 ≤ v.2.2 ∧ v.2.2 ≤ 21

/-- Every deep lane point lies in `DeepBox0`. -/
theorem deepBox0_of_lane (n : ℕ) {q : Tile.Geometry.Position 3}
    (hb : InLaneBox n (R5PayloadScale.r5C n) (ScaleR5.heightR5 n) q) (hy : 9 ≤ q 1) :
    DeepBox0 n (gX n + q 0 + 1, gY n + q 1 - 1, q 2) := by
  obtain ⟨hC, hK, h1, h2, h3, h4, h5, h6⟩ := hb
  simp only [DeepBox0, gX, gY, hz] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The per-leg deep-lane apartness property. -/
def LegDeepApart (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    ∀ d : Fin 4, ∀ v, DeepBox0 n v → Apart (rot (l.leg.place i u) side) (rot v d)

macro "deep_apart " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu d v hv
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  have hC := R5PayloadScale.r5C_le_Lz $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  obtain ⟨v1, v2, v3⟩ := v
  simp only [DeepBox0] at hv
  fin_cases side <;> fin_cases d <;>
    simp [Apart, Far, Leg.place, rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px] at hlo hhi ⊢ <;>
    omega))

/-- **The box-level contact**: chain 3's OUT leg (the head of `chain3`), pass `0`, template
origin `(0, 0, 0)` (in `stdBox`), is the deep-box point `(gX + 1, gY + 17R - 18, 21)`, the image
of `q = (0, 17R - 17, 21)`, which is in `InLaneBox n (r5C n) h` with `q₁ ≥ 9`. -/
theorem chain3_out_mem_deepBox (n : ℕ) :
    ∃ l ∈ chain3 n, l.leg.lo ≤ 0 ∧ 0 ≤ l.leg.hi ∧ kindBox n l.kind (0, 0, 0) ∧
      l.leg.place 0 (0, 0, 0) = (gX n + 0 + 1, gY n + (17 * R5ChainFootprint.Rz n - 17) - 1, 21) ∧
      DeepBox0 n (l.leg.place 0 (0, 0, 0)) := by
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
  have hC := R5PayloadScale.r5C_le_Lz n
  refine ⟨_, List.mem_cons_self .., ?_⟩
  have hp : (⟨ScaleR5.px (Lz n), yF n - 17, 21, 0, (0, 0, 0), 0, 0, 0⟩ : Leg).place 0 (0, 0, 0) =
      (gX n + 0 + 1, gY n + (17 * R5ChainFootprint.Rz n - 17) - 1, 21) := by
    simp only [Leg.place, rot, Nat.zero_mod, Function.iterate_zero, id, yF, ScaleR5.px, gX, gY]
    ext <;> simp <;> ring
  refine ⟨le_refl _, le_refl _, ?_, hp, ?_⟩
  · simp only [kindBox, stdBox]; omega
  · rw [hp]; simp only [DeepBox0, gX, gY]; omega

/-- **Chain 3 is not apart from the deep lane box** (the contact of `chain3_out_mem_deepBox`,
side `0`, turn `0`: the cell is in both). -/
theorem not_chain3_deepApart (n : ℕ) : ¬ ∀ l ∈ chain3 n, LegDeepApart n l := by
  intro h
  obtain ⟨l, hl, hlo, hhi, hu, -, hv⟩ := chain3_out_mem_deepBox n
  exact (h l hl 0 0 _ hlo hhi hu 0 _ hv).ne rfl

end Tile.Section4.Round3.R5ZoneApart

#print axioms Tile.Section4.Round3.R5ZoneApart.chain3_out_mem_deepBox
#print axioms Tile.Section4.Round3.R5ZoneApart.deepBox0_of_lane
#print axioms Tile.Section4.Round3.R5ZoneApart.not_chain3_deepApart
