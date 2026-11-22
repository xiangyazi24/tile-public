/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.F12Search
import Tile.MW17.Lemmas.TenBound
import Tile.MW17.Lemmas.RepLemma58
import Tile.MW17.Lemmas.ClaimU
import Tile.MW17.Lemmas.GrowsProduced
import Tile.MW17.Lemmas.Z3Zone
import Tile.MW17.Lemmas.WholeSeedCage
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F13: records for h-successful paths

For the proof of MW17 Theorem 6.1: every h-successful path has a `Record`.
`record_exists_of_short_clearance` is the main statement (the short geometric clearance suffices);
`record_exists_of_clearance` is the same under the original wider clearance and `record_exists` is
the form at the threshold `20 (|U| + 1)`.  The file is complete: no `sorry`, no `admit`, no
`native_decide`, no new axiom.

The proof first produces a visible horizontal glue on `ell`, applies the
windowed Lemma 5.8 and the repaired Lemma 5.10 search, eliminates the OUTSIDE
alternative using the simulation-zone theorem, and packages the resulting
branch as a `Record`.
-/

namespace MW17.F13

open Tile Tile.ATAM Tile.Blocks MW17
open Tile.Geometry
open MW17.Curve

universe u v

variable {Label : Type v} [DecidableEq Label]

private theorem tl_mem {P : List (PTile Label)} {i : ℕ}
    (hi : i < P.length) : tl P i ∈ P := by
  have h := List.getElem_mem hi
  simpa [tl, hi] using h

/-- Growth lies in the zone using ShapeFacts alone. -/
private theorem grown_tile_in_zone_without_threshold
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {Q : List (PTile Label)} (hQ : GrowsFrom S S.seedState Q)
    {a : PTile Label} (ha : a ∈ Q) :
    a.1 ∈ simulationZone m N := by
  obtain ⟨β, hβ, hplaced⟩ :=
    GrowsProduced.growsFrom_seed_producible S htemp hQ
  apply hEP.zone_mem β hβ a.1
  change β.1 a.1 ≠ none
  rw [hplaced a ha]
  simp

/-- Every tile of a path growing from the seed belongs to a producible
assembly and therefore lies in the simulation zone. -/
private theorem grown_tile_in_zone
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    {Q : List (PTile Label)} (hQ : GrowsFrom S S.seedState Q)
    {a : PTile Label} (ha : a ∈ Q) :
    a.1 ∈ simulationZone m N := by
  exact grown_tile_in_zone_without_threshold S htemp N m hEP hQ ha

private theorem outside_is_impossible_without_threshold
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (h : ∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
      ∃ a ∈ Q, a.1 ∉ simulationZone m N) : False := by
  rcases h with ⟨Q, hQ, a, ha, hout⟩
  exact hout (grown_tile_in_zone_without_threshold S htemp N m hEP hQ ha)

private theorem outside_is_impossible
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (h : ∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
      ∃ a ∈ Q, a.1 ∉ simulationZone m N) : False := by
  exact outside_is_impossible_without_threshold S htemp N m hEP h

/-- A lowest crossing on the odd doubled abscissa `ell2` is horizontal,
so its output direction is east or west. -/
private theorem visible_side_of_glue
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (hpath : IsPath S P) {g : ℕ}
    (hg : VisibleGlueOn P (ell2 S m) g) :
    ∃ s, VisibleOnEllIn S m P s := by
  let z : ℤ :=
    (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ)
  have hell : ell2 S m = 2 * z + 3 := by
    rfl
  have hnbr :=
    (Curve.nbr_iff (ps P g) (ps P (g + 1))).1
      (Curve.nbr_of_isPath hpath hg.1)
  rcases hnbr with hE | hW | hN | hS
  · refine ⟨Side.plus, ?_⟩
    refine ⟨g, hg, ?_⟩
    refine ⟨hg.1, ?_⟩
    funext q
    fin_cases q <;>
      simp [Side.dir, east, Direction.step, AxisSign.coefficient,
        Position.translate] <;> omega
  · refine ⟨Side.minus, ?_⟩
    refine ⟨g, hg, ?_⟩
    refine ⟨hg.1, ?_⟩
    funext q
    fin_cases q <;>
      simp [Side.dir, west, Direction.step, AxisSign.coefficient,
        Position.translate] <;> omega
  · exfalso
    have hx := hg.2.1
    rw [hell] at hx
    unfold mid2 at hx
    simp only [Pi.add_apply] at hx
    omega
  · exfalso
    have hx := hg.2.1
    rw [hell] at hx
    unfold mid2 at hx
    simp only [Pi.add_apply] at hx
    omega

/-- A visible crossing requires only explicit line clearance. -/
private theorem visible_side_exists_of_line_clearance
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hline : (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1 < (N : ℤ) * (m : ℤ))
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P) :
    ∃ s, VisibleOnEllIn S m P s := by
  let c : ℤ :=
    (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1
  have hmpos : 0 < (m : ℤ) := by
    have hm := scaleInt_pos m
    change 0 < (m : ℤ) at hm
    exact hm
  have hcard0 : 0 ≤ (S.tileSet.card : ℤ) := by
    positivity

  /- The first path tile is adjacent to a seed tile, whose x-coordinate is
  strictly below `2m`. -/
  obtain ⟨q, tq, hq, hinter⟩ := hP.1.2.2.2.1
  have hqseed : S.seed q ≠ none := by
    change S.seed q = some tq at hq
    rw [hq]
    simp
  have hcage :=
    hEP.cage q hqseed
  have hqx : q 0 < 2 * (m : ℤ) := by
    have hx := hcage.2.1
    change q 0 < 2 * (m : ℤ) at hx
    exact hx
  have hnbr0 : Curve.Nbr q (ps P 0) := by
    simpa [ps] using Curve.nbr_of_interacts hinter
  have hfirst0 : ps P 0 0 ≤ 2 * (m : ℤ) := by
    rcases (Curve.nbr_iff q (ps P 0)).1 hnbr0 with hE | hW | hN | hS <;>
      omega
  have hfactor0 : 0 ≤ 3 * (m : ℤ) + 1 := by omega
  have hprod0 :
      0 ≤ (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) :=
    mul_nonneg hcard0 hfactor0
  have hfirst : ps P 0 0 ≤ c := by
    dsimp [c]
    omega

  /- The last path tile has height `10m`.  Since it lies in the simulation
  zone, it must be in the vertical arm C. -/
  have hlen : 0 < P.length := List.length_pos_of_ne_nil hP.1.2.1
  let last : ℕ := P.length - 1
  have hlast : last < P.length := by
    dsimp [last]
    omega
  have hlastEq : last + 1 = P.length := by
    dsimp [last]
    omega
  have hlastY : ps P last 1 = hHeight m :=
    (hP.2 last hlast).2 hlastEq
  have hlastY10 : ps P last 1 = 10 * (m : ℤ) := by
    simpa [hHeight] using hlastY
  have hlastZone : ps P last ∈ simulationZone m N := by
    have hz := grown_tile_in_zone_without_threshold S htemp N m hEP hP.1
      (tl_mem hlast)
    simpa [ps] using hz
  change
    ((0 ≤ ps P last 0 ∧
        ps P last 0 ≤ ((N : ℤ) + 2) * (m : ℤ) - 1 ∧
        -(m : ℤ) ≤ ps P last 1 ∧
        ps P last 1 ≤ 2 * (m : ℤ) - 1) ∨
      (-(m : ℤ) ≤ ps P last 0 ∧ ps P last 0 ≤ -1 ∧
        0 ≤ ps P last 1 ∧ ps P last 1 ≤ (m : ℤ) - 1) ∨
      ((N : ℤ) * (m : ℤ) ≤ ps P last 0 ∧
        ps P last 0 ≤ ((N : ℤ) + 3) * (m : ℤ) - 1 ∧
        0 ≤ ps P last 1)) at hlastZone
  have hNx : (N : ℤ) * (m : ℤ) ≤ ps P last 0 := by
    rcases hlastZone with hA | hB | hC
    · have hy := hA.2.2.2
      exfalso
      omega
    · have hy := hB.2.2.2
      exfalso
      omega
    · exact hC.1

  have hcN : c < (N : ℤ) * (m : ℤ) := by
    simpa only [c] using hline
  have hclast : c < ps P last 0 := lt_of_lt_of_le hcN hNx

  /- A unit-step path from the first tile to the last crosses the half-integer
  line c+1/2. -/
  obtain ⟨g0, hg0zero, hg0last, hg0mid⟩ :=
    ClaimU.cross_up (S := S) (P := P) hP.1.1 c
      0 hfirst last (Nat.zero_le last) hlast hclast
  have hg0len : g0 + 1 < P.length := by
    dsimp [last] at hg0last
    omega
  have hell : ell2 S m = 2 * c + 1 := by
    dsimp [c]
    unfold ell2
    ring
  have hg0ell : mid2 P g0 0 = ell2 S m := by
    rw [hell]
    exact hg0mid
  obtain ⟨g, hg⟩ :=
    ClaimU.exists_visibleGlueOn (P := P) hg0len hg0ell
  exact visible_side_of_glue hP.1.1 hg

/-- An h-successful path crosses `ell`, and a lowest crossing has one of the
two horizontal polarities. -/
private theorem visible_side_exists
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P) :
    ∃ s, VisibleOnEllIn S m P s := by
  have hclear := TenBound.old_clearance_of_twenty S.tileSet.card (m : ℕ) N m.pos hN
  have hlineNat : S.tileSet.card * (3 * (m : ℕ) + 1) + 2 * (m : ℕ) + 1 < N * (m : ℕ) := by
    nlinarith only [hclear]
  have hline : (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1 < (N : ℤ) * (m : ℤ) := by
    exact_mod_cast hlineNat
  exact visible_side_exists_of_line_clearance S htemp N m hline hEP P hP

/-- Every abscissa in the record's cut interval lies far enough to the right
of the source seed for `seedClearOf_of_ge` to apply. -/
private theorem interval_lower_bound
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    {s : Side} {k : ℕ} (hwin : InWindow S m P s k)
    (x2 : ℤ)
    (hx : match s with
      | .plus => ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0
      | .minus => mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m) :
    4 * (m : ℤ) + 1 ≤ x2 := by
  have hmpos : 0 < (m : ℤ) := by
    have hm := scaleInt_pos m
    change 0 < (m : ℤ) at hm
    exact hm
  have hcard0 : 0 ≤ (S.tileSet.card : ℤ) := by
    positivity
  cases s with
  | plus =>
      change ell2 S m ≤ x2 ∧ x2 ≤ mid2 P k 0 at hx
      have hfactor0 : 0 ≤ 3 * (m : ℤ) + 1 := by omega
      have hprod0 :
          0 ≤ (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) :=
        mul_nonneg hcard0 hfactor0
      have hell : 4 * (m : ℤ) + 1 ≤ ell2 S m := by
        unfold ell2
        nlinarith [hprod0]
      exact le_trans hell hx.1
  | minus =>
      change
        ell2 S m -
            2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) ≤
              mid2 P k 0 ∧
          mid2 P k 0 < ell2 S m at hwin
      change mid2 P k 0 ≤ x2 ∧ x2 ≤ ell2 S m at hx
      calc
        4 * (m : ℤ) + 1 =
            ell2 S m -
              2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) := by
                unfold ell2
                ring
        _ ≤ mid2 P k 0 := hwin.1
        _ ≤ x2 := hx.1

/-- The shorter sample provides the original record and cut interfaces. -/
theorem record_exists_of_short_clearance {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : S.tileSet.card * (6 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m) :
    ∀ P : List (PTile Label), HSuccessful S m P → Nonempty (Record S m P) := by
  have hlineNat : S.tileSet.card * (3 * (m : ℕ) + 1) + 2 * (m : ℕ) + 1 < N * (m : ℕ) := by
    nlinarith only [hclear]
  have hline : (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1 < (N : ℤ) * (m : ℤ) := by
    exact_mod_cast hlineNat
  intro P hP
  obtain ⟨s, hvis⟩ := visible_side_exists_of_line_clearance S htemp N m hline hEP P hP
  obtain ⟨i, j, hpair, hwinI, hwinJ⟩ :=
    Rep58.lemma_5_8_window_of_short_clearance S htemp N m hclear hEP P hP s hvis
  rcases lemma_5_10_fullvis_without_threshold S htemp N m hEP P hP s hvis i j hpair with
    hout | hbranch
  · exact (outside_is_impossible_without_threshold S htemp N m hEP hout).elim
  · rcases hbranch with
      ⟨k, hk, D, hencl, hlow, hsame, hturn, hfull⟩
    have hvside : VSide P s k := by
      rcases hk with rfl | rfl
      · exact hpair.2.2.2.2.1
      · exact hpair.2.2.2.2.2.1
    have hwinK : InWindow S m P s k := by
      rcases hk with rfl | rfl
      · exact hwinI
      · exact hwinJ
    cases s with
    | plus =>
      refine ⟨{ s := .plus
                k := k
                D := D
                vis := hvis
                encl := hencl
                low := hlow
                same := hsame
                turn := hturn
                cut := ⟨hvside, hwinK.1⟩
                full := hfull
                clear := fun x2 hx => Rep58.seedClearOf_of_ge_without_threshold S htemp N m hEP x2
                  (interval_lower_bound hwinK x2 hx) }⟩
    | minus =>
      refine ⟨{ s := .minus
                k := k
                D := D
                vis := hvis
                encl := hencl
                low := hlow
                same := hsame
                turn := hturn
                cut := ⟨hvside, hwinK.2⟩
                full := hfull
                clear := fun x2 hx => Rep58.seedClearOf_of_ge_without_threshold S htemp N m hEP x2
                  (interval_lower_bound hwinK x2 hx) }⟩

/-- Compatibility with the original, wider numerical clearance. -/
theorem record_exists_of_clearance {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : 2 * S.tileSet.card * (3 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m) :
    ∀ P : List (PTile Label), HSuccessful S m P → Nonempty (Record S m P) := by
  apply record_exists_of_short_clearance S htemp N m ?_ hEP
  nlinarith only [hclear]

/-- Every h-successful path has a record (ANSWER-d8 section 9.4 (R), H4/H5). -/
theorem record_exists {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    ∀ P : List (PTile Label), HSuccessful S m P → Nonempty (Record S m P) := by
  exact record_exists_of_clearance S htemp N m
    (TenBound.old_clearance_of_twenty S.tileSet.card (m : ℕ) N m.pos hN) hEP

end MW17.F13
