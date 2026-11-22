/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.RepKey
import Tile.MW17.Lemmas.Z3Zone
import Tile.MW17.Lemmas.WholeSeedCage
import Mathlib.Combinatorics.Pigeonhole
import Tile.MW17.Lemmas.Record
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Lemma 5.8 (REP)

Coordinates of an h-successful path form a simple unit-step lattice path whose last point is
strictly highest, so `RepKey` applies: the lowest crossings of the columns beyond the visible
glue on `ℓ` (in its direction) come after it, point the same way and are ordered like their
columns.  Pigeonhole over `3|S|m+1` such columns gives two lowest crossings with equal
output glue at horizontal distance `≥ 3m`; Z3 puts both in the band `[-m, 2m-1]`.
-/

namespace MW17

/-- The glue with index `u` lies on one of the first `|S|(3m+1)+1` columns beyond `ℓ` on side `s`
(paper S17, L1). Abscissae are doubled. -/
def InWindow {Label : Type*} [DecidableEq Label] (S : Tile.ATAM.System 2 Label) (m : ℕ+)
    (P : List (PTile Label))
    (s : Side) (u : ℕ) : Prop :=
  match s with
  | .plus => ell2 S m < mid2 P u 0 ∧
      mid2 P u 0 ≤ ell2 S m + 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1)
  | .minus => ell2 S m - 2 * ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 1) ≤ mid2 P u 0 ∧
      mid2 P u 0 < ell2 S m

namespace Rep58

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

theorem tl_cons_zero {Label : Type*} (c : PTile Label) (rest : List (PTile Label)) :
    tl (c :: rest) 0 = c := by
  simp [tl]

theorem tl_cons_succ {Label : Type*} (c : PTile Label) (rest : List (PTile Label)) (i : ℕ) :
    tl (c :: rest) (i + 1) = tl rest i := by
  simp [tl]

theorem tl_mem {Label : Type*} (P : List (PTile Label)) (k : ℕ) (hk : k < P.length) :
    tl P k ∈ P := by
  unfold tl
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem _

theorem nodup_of_inj {Label : Type*} : ∀ (P : List (PTile Label)),
    (∀ i j, i < P.length → j < P.length → ps P i = ps P j → i = j) → (P.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | c :: rest, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_of_inj rest (fun i j hi hj hij => ?_)⟩
    · obtain ⟨a, ha, hac⟩ := List.mem_map.1 hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      have := h (i + 1) 0 (by simp; omega) (by simp) (by
        show (tl (c :: rest) (i + 1)).1 = (tl (c :: rest) 0).1
        rw [tl_cons_succ, tl_cons_zero, tl, List.getD_eq_getElem _ _ hi]
        exact hac)
      omega
    · have := h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by
        show (tl (c :: rest) (i + 1)).1 = (tl (c :: rest) (j + 1)).1
        rw [tl_cons_succ, tl_cons_succ]
        exact hij)
      omega

theorem plp_of {Label : Type*} (law : Model.InteractionLaw (GluePort Label)) :
    ∀ (P : List (PTile Label)) (parent : PTile Label),
    (P ≠ [] → PositiveRouteStep law parent (tl P 0)) →
    (∀ i, i + 1 < P.length → PositiveRouteStep law (tl P i) (tl P (i + 1))) →
    PositiveLabeledPath law parent P
  | [], parent, _, _ => .nil parent
  | c :: rest, parent, h0, hs => by
    refine .cons ?_ (plp_of law rest c (fun hne => ?_) (fun i hi => ?_))
    · have := h0 (List.cons_ne_nil c rest)
      rwa [tl_cons_zero] at this
    · have hl : 0 < rest.length := List.length_pos_of_ne_nil hne
      have := hs 0 (by simp; omega)
      rwa [tl_cons_zero, tl_cons_succ] at this
    · have := hs (i + 1) (by simp; omega)
      rwa [tl_cons_succ, tl_cons_succ] at this

/-! The following helpers isolate arithmetic and finite-pigeonhole work in separate commands.
Each helper therefore receives the default heartbeat budget independently. -/

theorem index_lt_length_of_le_last {α : Type*} (P : List α) {n k : ℕ}
    (hlen : P.length = n + 1) (hk : k ≤ n) : k < P.length := by
  omega

theorem index_lt_length_of_lt_last {α : Type*} (P : List α) {n k : ℕ}
    (hlen : P.length = n + 1) (hk : k < n) : k < P.length :=
  index_lt_length_of_le_last P hlen hk.le

theorem has_glue_of_lt_last {Label : Type*} (P : List (PTile Label)) {n k : ℕ}
    (hlen : P.length = n + 1) (hk : k < n) : HasGlue P k := by
  unfold HasGlue
  exact index_lt_length_of_le_last P hlen (k := k + 1) (Nat.succ_le_of_lt hk)

theorem lt_last_of_has_glue {Label : Type*} (P : List (PTile Label)) {n k : ℕ}
    (hlen : P.length = n + 1) (hk : HasGlue P k) : k < n := by
  unfold HasGlue at hk
  omega

theorem succ_ne_succ_of_lt {a b : ℕ} (h : a < b) : a + 1 ≠ b + 1 := by
  omega

theorem repkey_adj_of_path_step {Label : Type*}
    (law : Model.InteractionLaw (GluePort Label)) (P : List (PTile Label)) (j : ℕ)
    (h : PositiveRouteStep law (tl P j) (tl P (j + 1))) :
    (ps P (j + 1) 1 = ps P j 1 ∧
      (ps P (j + 1) 0 = ps P j 0 + 1 ∨ ps P (j + 1) 0 = ps P j 0 - 1)) ∨
    (ps P (j + 1) 0 = ps P j 0 ∧
      (ps P (j + 1) 1 = ps P j 1 + 1 ∨ ps P (j + 1) 1 = ps P j 1 - 1)) := by
  obtain ⟨e, he, -⟩ := h
  have he' : Position.translate e.step (ps P (j + 1)) = ps P j := he
  have h0 := congrFun he' 0
  have h1 := congrFun he' 1
  simp only [Position.translate_apply] at h0 h1
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
      north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

theorem first_tile_coordinate_bounds {Label : Type*}
    (law : Model.InteractionLaw (GluePort Label)) (P : List (PTile Label))
    (q : Position 2) (t : TileType 2 (GluePort Label))
    (h : PositiveRouteStep law (q, t) (tl P 0)) :
    ps P 0 0 ≤ q 0 + 1 ∧ ps P 0 1 ≤ q 1 + 1 := by
  obtain ⟨e, he, -⟩ := h
  have he' : Position.translate e.step (ps P 0) = q := he
  have h0 := congrFun he' 0
  have h1 := congrFun he' 1
  simp only [Position.translate_apply] at h0 h1
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
      north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

theorem height_below_of_adj (X Y : ℕ → ℤ) {n k : ℕ} {H : ℤ}
    (hadj : RepKey.Adj X Y n) (hk : k < n) (hprev : Y k < H) (hne : Y (k + 1) ≠ H) :
    Y (k + 1) < H := by
  rcases hadj k hk with ⟨hy, -⟩ | ⟨-, hy | hy⟩
  · rw [hy]
    exact hprev
  · omega
  · omega

theorem band_of_simulation_zone (m : ℕ+) (N : ℕ) (p : Pos)
    (hz : p ∈ simulationZone m N) (h0 : 0 ≤ p 0)
    (h1 : p 0 < (N : ℤ) * (m : ℤ)) :
    -(m : ℤ) ≤ p 1 ∧ p 1 ≤ 2 * (m : ℤ) - 1 := by
  simp only [simulationZone, Set.mem_setOf_eq] at hz
  rcases hz with ⟨-, -, c, d⟩ | ⟨a, b, -, -⟩ | ⟨a, -, -⟩
  · exact ⟨c, d⟩
  · omega
  · omega

theorem right_of_simulation_zone_at_height (m : ℕ+) (N : ℕ) (p : Pos)
    (hz : p ∈ simulationZone m N) (hy : p 1 = hHeight m) :
    (N : ℤ) * (m : ℤ) ≤ p 0 := by
  simp only [simulationZone, Set.mem_setOf_eq] at hz
  unfold hHeight at hy
  rcases hz with ⟨-, -, -, d⟩ | ⟨-, -, -, d⟩ | ⟨a, -, -⟩
  · omega
  · omega
  · exact a

theorem cast_twenty_bound (c N : ℕ) (h : 20 * (c + 1) ≤ N) :
    (20 : ℤ) * ((c : ℤ) + 1) ≤ (N : ℤ) := by
  exact_mod_cast h

theorem window_fits_in_simulation_zone (T N M A : ℤ)
    (hT : 0 ≤ T) (hM : 1 ≤ M) (hN : 20 * (T + 1) ≤ N)
    (hA : A = T * (3 * M + 1)) : 2 * A + 2 * M + 3 < N * M := by
  have hM0 : 0 ≤ M := by omega
  have h1 : 20 * (T + 1) * M ≤ N * M := mul_le_mul_of_nonneg_right hN hM0
  have h2 : T * 1 ≤ T * M := mul_le_mul_of_nonneg_left hM hT
  rw [hA]
  nlinarith

theorem cast_succ_le_of_mem_range {t C : ℕ} (h : t ∈ Finset.range C) :
    (t : ℤ) + 1 ≤ (C : ℤ) := by
  have ht : t + 1 ≤ C := by
    have := Finset.mem_range.1 h
    omega
  exact_mod_cast ht

theorem column_center_bounds (A M eps t : ℤ)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (htA : t + 1 ≤ A + 1)
    (heps : eps = 1 ∨ eps = -1) :
    2 * M ≤ A + 2 * M + 1 + eps * (t + 1) ∧
      A + 2 * M + 1 + eps * (t + 1) ≤ 2 * A + 2 * M + 2 := by
  rcases heps with rfl | rfl <;> constructor <;> omega

theorem column_crossing_bounds (x0 xn c A M R : ℤ)
    (hx0 : x0 ≤ 2 * M) (hlo : 2 * M ≤ c) (hhi : c ≤ 2 * A + 2 * M + 2)
    (hbig : 2 * A + 2 * M + 3 < R) (hxn : R ≤ xn) : x0 ≤ c ∧ c < xn := by
  constructor <;> omega

theorem sub_eq_of_eq_add {x y eps : ℤ} (h : y = x + eps) : y - x = eps := by
  omega

theorem coordinates_of_output_dir {Label : Type*} (P : List (PTile Label))
    (s : Side) (k : ℕ) (eps : ℤ) (heps : s.dir.step 0 = eps)
    (hstep : s.dir.step 1 = 0) (hout : OutputDir P k s.dir) :
    ps P (k + 1) 0 = ps P k 0 + eps ∧ ps P (k + 1) 1 = ps P k 1 := by
  have h := hout.2
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Position.translate_apply, heps, hstep] at h0 h1
  constructor <;> omega

theorem lowest_of_visible_glue {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (n : ℕ) (A : ℤ) (w : ℕ)
    (hlen : P.length = n + 1)
    (hell : ell2 S m = 2 * (A + 2 * (m : ℤ) + 1) + 1)
    (hw : VisibleGlueOn P (ell2 S m) w) :
    RepKey.Lowest (fun k => ps P k 0) (fun k => ps P k 1) n
      (2 * (A + 2 * (m : ℤ) + 1) + 1) w := by
  obtain ⟨hwg, hwx, hwlow⟩ := hw
  have hwx' : ps P w 0 + ps P (w + 1) 0 = ell2 S m := hwx
  refine ⟨⟨lt_last_of_has_glue P hlen hwg, by dsimp only; rw [hwx', hell]⟩, ?_⟩
  intro k ⟨hk, hkx⟩
  dsimp only at hkx ⊢
  by_cases hkw : k = w
  · subst hkw
    exact le_rfl
  · have hnot := hwlow k (has_glue_of_lt_last P hlen hk) hkw (by
      show ps P k 0 + ps P (k + 1) 0 = ell2 S m
      rw [hkx, hell])
    exact not_lt.1 hnot

theorem column_beyond_product_positive
    {xv xv' xf xf' A M eps r : ℤ}
    (heps : eps = 1 ∨ eps = -1) (hstep : xv' - xv = eps)
    (hbase : xv + xv' = 2 * (A + 2 * M + 1) + 1)
    (htarget : xf + xf' = 2 * (A + 2 * M + 1 + eps * (r + 1)) + 1)
    (hr : 0 ≤ r) : 0 < (xv' - xv) * ((xf + xf') - (xv + xv')) := by
  rw [hstep, hbase, htarget]
  rcases heps with rfl | rfl <;> omega

theorem image_fiber_capacity (r c M : ℕ) (h : r ≤ c) :
    r * (3 * M) < c * (3 * M + 1) + 1 := by
  have h1 := Nat.mul_le_mul_right (3 * M) h
  have h2 : c * (3 * M) ≤ c * (3 * M + 1) :=
    Nat.mul_le_mul_left c (by omega)
  omega

theorem range_fiber_far_pair {α : Type*} [DecidableEq α]
    (g : ℕ → α) (B : Finset α) (C M : ℕ)
    (hmaps : ∀ a ∈ Finset.range C, g a ∈ B)
    (hcard : B.card * M < (Finset.range C).card) (hM : 1 ≤ M) :
    ∃ t1 t2, t1 ∈ Finset.range C ∧ t2 ∈ Finset.range C ∧
      g t1 = g t2 ∧ M ≤ t2 - t1 ∧ t1 < t2 := by
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  have hy' : M < ((Finset.range C).filter (fun x => g x = y)).card := hy
  obtain ⟨t1, ht1, hmin⟩ := Finset.exists_min_image
    ((Finset.range C).filter (fun x => g x = y)) id
    (Finset.card_pos.1 (by omega))
  obtain ⟨t2, ht2, hmax⟩ := Finset.exists_max_image
    ((Finset.range C).filter (fun x => g x = y)) id
    (Finset.card_pos.1 (by omega))
  have hsub : ((Finset.range C).filter (fun x => g x = y)) ⊆ Finset.Icc t1 t2 :=
    fun x hx => Finset.mem_Icc.2 ⟨hmin x hx, hmax x hx⟩
  have hcc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcc
  have hgap : M ≤ t2 - t1 := by omega
  have ht12 : t1 < t2 := by omega
  obtain ⟨ht1r, ht1y⟩ := Finset.mem_filter.1 ht1
  obtain ⟨ht2r, ht2y⟩ := Finset.mem_filter.1 ht2
  exact ⟨t1, t2, ht1r, ht2r, ht1y.trans ht2y.symm, hgap, ht12⟩

theorem cast_gap_to_int {M t1 t2 : ℕ} (h12 : t1 ≤ t2) (hgap : 3 * M ≤ t2 - t1) :
    3 * (M : ℤ) ≤ (t2 : ℤ) - (t1 : ℤ) := by
  have h : (((3 * M : ℕ) : ℤ)) ≤ ((t2 - t1 : ℕ) : ℤ) := by
    exact_mod_cast hgap
  push_cast [Nat.cast_sub h12] at h
  exact h

theorem cast_nat_lt {a b : ℕ} (h : a < b) : (a : ℤ) < (b : ℤ) := by
  exact_mod_cast h

theorem column_order_product_positive
    {x1 x1' x2 x2' A M eps r1 r2 : ℤ}
    (heps : eps = 1 ∨ eps = -1) (hstep : x1' - x1 = eps)
    (hleft : x1 + x1' = 2 * (A + 2 * M + 1 + eps * (r1 + 1)) + 1)
    (hright : x2 + x2' = 2 * (A + 2 * M + 1 + eps * (r2 + 1)) + 1)
    (h12 : r1 < r2) : 0 < (x1' - x1) * ((x2 + x2') - (x1 + x1')) := by
  rw [hstep, hleft, hright]
  rcases heps with rfl | rfl <;> omega

theorem twice_source_of_sum_and_step {x y eps c : ℤ}
    (hsum : x + y = c) (hstep : y - x = eps) : 2 * x + eps = c := by
  omega

theorem abscissa_in_simulation_zone
    {x c A M R eps : ℤ} (hM : 0 ≤ M) (heps : eps = 1 ∨ eps = -1)
    (hx : 2 * x + eps = 2 * c + 1) (hlo : 2 * M ≤ c)
    (hhi : c ≤ 2 * A + 2 * M + 2) (hbig : 2 * A + 2 * M + 3 < R) :
    0 ≤ x ∧ x < R := by
  rcases heps with rfl | rfl <;> constructor <;> omega

theorem visible_of_repkey_vis {Label : Type*} (P : List (PTile Label)) (n k : ℕ)
    (hlen : P.length = n + 1)
    (hk : RepKey.Vis (fun k => ps P k 0) (fun k => ps P k 1) n k) : Visible P k := by
  obtain ⟨hkn, hky, hkv⟩ := hk
  refine ⟨has_glue_of_lt_last P hlen hkn, hky, fun j hj hjk => ?_⟩
  exact hkv j (lt_last_of_has_glue P hlen hj) hjk

theorem output_dir_of_coordinates {Label : Type*} (P : List (PTile Label))
    (s : Side) (n k : ℕ) (eps : ℤ) (hlen : P.length = n + 1) (hk : k < n)
    (heps : s.dir.step 0 = eps) (hstep : s.dir.step 1 = 0)
    (hx : ps P (k + 1) 0 - ps P k 0 = eps) (hy : ps P (k + 1) 1 = ps P k 1) :
    OutputDir P k s.dir := by
  refine ⟨has_glue_of_lt_last P hlen hk, pos_ext ?_ ?_⟩
  · simp only [Position.translate_apply, heps]
    omega
  · simp only [Position.translate_apply, hstep]
    omega

theorem in_window_of_midpoint {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side) (u : ℕ)
    (A eps r : ℤ)
    (hA : A = (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1))
    (heps : s.dir.step 0 = eps)
    (hmid : mid2 P u 0 = ell2 S m + 2 * eps * (r + 1))
    (hr0 : 0 ≤ r) (hrA : r + 1 ≤ A + 1) : InWindow S m P s u := by
  cases s
  · simp only [Side.dir, east_step_zero] at heps
    have he : eps = 1 := heps.symm
    subst eps
    show _ ∧ _
    rw [hmid, ← hA]
    constructor <;> omega
  · simp only [Side.dir, west_step_zero] at heps
    have he : eps = -1 := heps.symm
    subst eps
    show _ ∧ _
    rw [hmid, ← hA]
    constructor <;> omega

theorem pair_horizontal_bounds {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) (P : List (PTile Label)) (s : Side) (i j : ℕ)
    (A eps r1 r2 : ℤ) (heps : s.dir.step 0 = eps)
    (hell : ell2 S m = 2 * (A + 2 * (m : ℤ) + 1) + 1)
    (hxi : 2 * ps P i 0 + eps = 2 * (A + 2 * (m : ℤ) + 1 + eps * (r1 + 1)) + 1)
    (hxj : 2 * ps P j 0 + eps = 2 * (A + 2 * (m : ℤ) + 1 + eps * (r2 + 1)) + 1)
    (hr1 : 0 ≤ r1) (hgap : 3 * (m : ℤ) ≤ r2 - r1) :
    match s with
    | .plus => ell2 S m < 2 * ps P i 0 ∧ 3 * (m : ℤ) ≤ ps P j 0 - ps P i 0
    | .minus => 2 * ps P i 0 < ell2 S m ∧ 3 * (m : ℤ) ≤ ps P i 0 - ps P j 0 := by
  cases s
  · simp only [Side.dir, east_step_zero] at heps
    have he : eps = 1 := heps.symm
    rw [he] at hxi hxj
    dsimp only
    rw [hell]
    constructor <;> omega
  · simp only [Side.dir, west_step_zero] at heps
    have he : eps = -1 := heps.symm
    rw [he] at hxi hxj
    dsimp only
    rw [hell]
    constructor <;> omega

theorem abs_sub_le_three_mul_of_band (a b m : ℤ)
    (ha : -m ≤ a ∧ a ≤ 2 * m - 1) (hb : -m ≤ b ∧ b ≤ 2 * m - 1) :
    |b - a| ≤ 3 * m := by
  rw [abs_le]
  constructor <;> omega

/-- Sampling `3Km+1` columns gives tighter bounds than the full stored window. -/
theorem short_column_center_bounds (K M A eps t : ℤ)
    (hA : A = K * (3 * M + 1)) (ht : 0 ≤ t)
    (htB : t + 1 ≤ 3 * K * M + 1) (heps : eps = 1 ∨ eps = -1) :
    K + 2 * M ≤ A + 2 * M + 1 + eps * (t + 1) ∧
      A + 2 * M + 1 + eps * (t + 1) ≤ K * (6 * M + 1) + 2 * M + 2 := by
  rw [hA]
  rcases heps with rfl | rfl <;> constructor <;> nlinarith

/-- The shorter clearance places every sampled half-integer line between the path endpoints. -/
theorem short_column_crossing_bounds (x0 xn c K M R : ℤ)
    (hK : 0 ≤ K) (hx0 : x0 ≤ 2 * M) (hlo : K + 2 * M ≤ c)
    (hhi : c ≤ K * (6 * M + 1) + 2 * M + 2)
    (hbig : K * (6 * M + 1) + 2 * M + 3 < R) (hxn : R ≤ xn) :
    x0 ≤ c ∧ c < xn := by
  constructor <;> omega

/-- Both output polarities put the source tile of a sampled crossing inside the horizontal band. -/
theorem short_abscissa_in_simulation_zone
    {x c K M R eps : ℤ} (hK : 0 ≤ K) (hM : 0 ≤ M) (heps : eps = 1 ∨ eps = -1)
    (hx : 2 * x + eps = 2 * c + 1) (hlo : K + 2 * M ≤ c)
    (hhi : c ≤ K * (6 * M + 1) + 2 * M + 2)
    (hbig : K * (6 * M + 1) + 2 * M + 3 < R) :
    0 ≤ x ∧ x < R := by
  rcases heps with rfl | rfl <;> constructor <;> omega

/-- The shorter sampling radius is contained in the original stored window. -/
theorem short_window_radius_le (K M : ℤ) (hK : 0 ≤ K) :
    3 * K * M + 1 ≤ K * (3 * M + 1) + 1 := by
  nlinarith

/-- At most `K` colors require only `3Km+1` sampled columns for separation `3m`. -/
theorem short_image_fiber_capacity (r K M : ℕ) (h : r ≤ K) :
    r * (3 * M) < 3 * K * M + 1 := by
  calc
    r * (3 * M) ≤ K * (3 * M) := Nat.mul_le_mul_right (3 * M) h
    _ = 3 * K * M := by ring
    _ < 3 * K * M + 1 := by omega

/-- Cast the short clearance before entering the geometric proof's larger context. -/
theorem cast_short_clearance (K N : ℕ) (m : ℕ+)
    (hclear : K * (6 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ)) :
    (K : ℤ) * (6 * (m : ℤ) + 1) + 2 * (m : ℤ) + 3 < (N : ℤ) * (m : ℤ) := by
  exact_mod_cast hclear

/-- Normalize the short sampling radius at abstract inventory size and scale. -/
theorem cast_short_window_radius (K : ℕ) (m : ℕ+) :
    ((3 * K * (m : ℕ) + 1 : ℕ) : ℤ) = 3 * (K : ℤ) * (m : ℤ) + 1 := by
  push_cast <;> ring

/-- Lemma 5.8 with the shorter sampling clearance and the original stored window. -/
theorem lemma_5_8_window_of_short_clearance.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : S.tileSet.card * (6 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j ∧ InWindow S m P s i ∧ InWindow S m P s j := by
  classical
  obtain ⟨⟨⟨hstepP, hinjP⟩, hne, hvac, ⟨q, t, hq, hqi⟩, hinv⟩, hH⟩ := hP
  have hqi' := hqi
  obtain ⟨n, hlen⟩ : ∃ n, P.length = n + 1 :=
    ⟨P.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  have hm : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast m.pos
  -- unit steps
  have hadj : RepKey.Adj (fun k => ps P k 0) (fun k => ps P k 1) n := by
    intro j hj
    exact repkey_adj_of_path_step S.glue.interactionLaw P j
      (hstepP j (index_lt_length_of_le_last P hlen (k := j + 1) (Nat.succ_le_of_lt hj)))
  have hinj : ∀ i j, i ≤ n → j ≤ n → (fun k => ps P k 0) i = (fun k => ps P k 0) j →
      (fun k => ps P k 1) i = (fun k => ps P k 1) j → i = j := by
    intro i j hi hj h0 h1
    exact hinjP i j (index_lt_length_of_le_last P hlen hi)
      (index_lt_length_of_le_last P hlen hj) (pos_ext h0 h1)
  -- seed cage and first tile
  have hqs : q ∈ S.seed.support := by
    show S.seed q ≠ none
    have : S.seed q = some t := hq
    rw [this]
    exact Option.some_ne_none t
  have hcage := hEP.cage q hqs
  simp only [scaleInt] at hcage
  have hP0 : ps P 0 0 ≤ q 0 + 1 ∧ ps P 0 1 ≤ q 1 + 1 :=
    first_tile_coordinate_bounds S.glue.interactionLaw P q t hqi
  -- heights
  have hYn : ps P n 1 = hHeight m :=
    (hH n (index_lt_length_of_le_last P hlen le_rfl)).2 hlen.symm
  have hYne : ∀ k, k < n → ps P k 1 ≠ hHeight m := fun k hk h => by
    have hlast := (hH k (index_lt_length_of_lt_last P hlen hk)).1 h
    exact (succ_ne_succ_of_lt hk) (hlast.trans hlen)
  have hlow : ∀ k, k < n → ps P k 1 < hHeight m := by
    intro k
    induction k with
    | zero =>
      intro _
      clear * - hP0 hcage
      unfold hHeight
      omega
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 := hYne (k + 1) hk
      exact height_below_of_adj _ _ hadj (Nat.lt_of_succ_lt hk) h1 h2
  have htop : ∀ k, k < n → (fun k => ps P k 1) k < (fun k => ps P k 1) n := by
    intro k hk
    dsimp only
    rw [hYn]
    exact hlow k hk
  -- producibility and the zone
  have hnd : (P.map Prod.fst).Nodup := nodup_of_inj P (fun i j hi hj h => hinjP i j hi hj h)
  have hchain : PositiveLabeledPath S.glue.interactionLaw (q, t) P :=
    plp_of S.glue.interactionLaw P (q, t) (fun _ => hqi') (fun i hi => hstepP i hi)
  obtain ⟨F, hF, hFP, -⟩ :=
    S.replayPositivePath htemp S.seedState (q, t) P hq hchain hnd hinv hvac
  have hzone : ∀ k, k ≤ n → ps P k ∈ simulationZone m N := by
    intro k hk
    have hmem : tl P k ∈ P := tl_mem P k (index_lt_length_of_le_last P hlen hk)
    apply hEP.zone_mem F (System.FiniteProduces.toProduces S hF)
    show F.1 (tl P k).1 ≠ none
    rw [hFP _ hmem]
    exact Option.some_ne_none _
  have hband : ∀ k, k ≤ n → 0 ≤ ps P k 0 → ps P k 0 < (N : ℤ) * (m : ℤ) →
      -(m : ℤ) ≤ ps P k 1 ∧ ps P k 1 ≤ 2 * (m : ℤ) - 1 := by
    intro k hk h0 h1
    exact band_of_simulation_zone m N (ps P k) (hzone k hk) h0 h1
  have hXn : (N : ℤ) * (m : ℤ) ≤ ps P n 0 :=
    right_of_simulation_zone_at_height m N (ps P n) (hzone n le_rfl) hYn
  -- constants
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = (S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hbig := cast_short_clearance S.tileSet.card N m hclear
  have hell : ell2 S m = 2 * (A + 2 * (m : ℤ) + 1) + 1 := by
    unfold ell2
    rw [hA]
    ring
  obtain ⟨eps, heps_def⟩ : ∃ e : ℤ, s.dir.step 0 = e := ⟨_, rfl⟩
  have heps : eps = 1 ∨ eps = -1 := by
    rw [← heps_def]
    cases s <;> simp [Side.dir]
  have hstep1 : s.dir.step 1 = 0 := by cases s <;> simp [Side.dir]
  -- the visible glue on ℓ
  obtain ⟨v, ⟨hvg, hvx, hvlow⟩, hvo⟩ := hvis
  have hvn : v < n := lt_last_of_has_glue P hlen hvg
  have hvdir : ps P (v + 1) 0 = ps P v 0 + eps ∧ ps P (v + 1) 1 = ps P v 1 :=
    coordinates_of_output_dir P s v eps heps_def hstep1 hvo
  have lowest_of_glueOn : ∀ w, VisibleGlueOn P (ell2 S m) w →
      RepKey.Lowest (fun k => ps P k 0) (fun k => ps P k 1) n
        (2 * (A + 2 * (m : ℤ) + 1) + 1) w :=
    fun w hw => lowest_of_visible_glue S m P n A w hlen hell hw
  have hvL := lowest_of_glueOn v ⟨hvg, hvx, hvlow⟩
  have hvV := RepKey.lowest_vis _ _ n hadj hinj _ v hvL
  -- columns beyond ℓ in direction eps
  have hX0 : ps P 0 0 ≤ 2 * (m : ℤ) := by
    have hc := hcage.2.1
    clear * - hc hP0
    omega
  set C0 : ℕ := 3 * S.tileSet.card * (m : ℕ) + 1 with hC0
  have hC0z : ((C0 : ℕ) : ℤ) = 3 * (S.tileSet.card : ℤ) * (m : ℤ) + 1 := by
    rw [hC0]
    exact cast_short_window_radius S.tileSet.card m
  have hC0le : (C0 : ℤ) ≤ A + 1 := by
    rw [hC0z, hA]
    exact short_window_radius_le (S.tileSet.card : ℤ) (m : ℤ) (Int.natCast_nonneg _)
  have hcol_range : ∀ tt ∈ Finset.range C0,
      (S.tileSet.card : ℤ) + 2 * (m : ℤ) ≤
        A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1) ∧
      A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1) ≤
        (S.tileSet.card : ℤ) * (6 * (m : ℤ) + 1) + 2 * (m : ℤ) + 2 := by
    intro tt htt
    have h1 := cast_succ_le_of_mem_range htt
    rw [hC0z] at h1
    exact short_column_center_bounds (S.tileSet.card : ℤ) (m : ℤ) A eps (tt : ℤ)
      hA (Int.natCast_nonneg _) h1 heps
  have hexists : ∀ tt ∈ Finset.range C0, ∃ f, RepKey.Lowest (fun k => ps P k 0)
      (fun k => ps P k 1) n (2 * (A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1)) + 1) f := by
    intro tt htt
    obtain ⟨hlo, hhi⟩ := hcol_range tt htt
    have hcross := short_column_crossing_bounds (ps P 0 0) (ps P n 0)
      (A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1)) (S.tileSet.card : ℤ) (m : ℤ)
      ((N : ℤ) * (m : ℤ)) (Int.natCast_nonneg _) hX0 hlo hhi hbig hXn
    apply RepKey.lowest_exists
    obtain ⟨j, hj, hjx⟩ := RepKey.cross_exists (fun k => ps P k 0) (fun k => ps P k 1) n hadj
      (A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1)) hcross.1 n le_rfl hcross.2
    exact ⟨j, hj, hjx⟩
  choose! f hf using hexists
  have hfV : ∀ tt ∈ Finset.range C0, RepKey.Vis (fun k => ps P k 0) (fun k => ps P k 1) n (f tt) :=
    fun tt htt => RepKey.lowest_vis _ _ n hadj hinj _ (f tt) (hf tt htt)
  have hfx : ∀ tt ∈ Finset.range C0, ps P (f tt) 0 + ps P (f tt + 1) 0 =
      2 * (A + 2 * (m : ℤ) + 1 + eps * ((tt : ℤ) + 1)) + 1 := fun tt htt => (hf tt htt).1.2
  have hafter : ∀ tt ∈ Finset.range C0, v < f tt ∧ ps P (f tt + 1) 0 - ps P (f tt) 0 = eps := by
    intro tt htt
    have hvx2 : ps P v 0 + ps P (v + 1) 0 = 2 * (A + 2 * (m : ℤ) + 1) + 1 := hvL.1.2
    have hvstep : ps P (v + 1) 0 - ps P v 0 = eps := sub_eq_of_eq_add hvdir.1
    have h := RepKey.after_visible (fun k => ps P k 0) (fun k => ps P k 1) n hadj hinj htop v
      (f tt) hvV (hfV tt htt) (column_beyond_product_positive
        (xv := ps P v 0) (xv' := ps P (v + 1) 0)
        (xf := ps P (f tt) 0) (xf' := ps P (f tt + 1) 0)
        (A := A) (M := (m : ℤ)) (eps := eps) (r := (tt : ℤ))
        heps hvstep hvx2 (hfx tt htt) (by positivity))
    exact ⟨h.1, h.2.trans hvstep⟩
  -- pigeonhole on the output glue
  have hmaps : ∀ a ∈ Finset.range C0,
      ty P (f a) s.dir ∈ S.tileSet.image (fun τ => τ s.dir) := by
    intro a ha
    have hfn := (hf a ha).1.1
    exact Finset.mem_image.2 ⟨ty P (f a),
      hinv _ (tl_mem P (f a) (index_lt_length_of_lt_last P hlen hfn)), rfl⟩
  have hcard : (S.tileSet.image (fun τ => τ s.dir)).card * (3 * (m : ℕ)) <
      (Finset.range C0).card := by
    rw [Finset.card_range, hC0]
    exact short_image_fiber_capacity (S.tileSet.image (fun τ => τ s.dir)).card S.tileSet.card
        (m : ℕ)
      (Finset.card_image_le (s := S.tileSet) (f := fun τ => τ s.dir))
  have hm3 : 1 ≤ 3 * (m : ℕ) := by
    have hmpos := m.pos
    clear * - hmpos
    omega
  obtain ⟨t1, t2, ht1r, ht2r, hty, hgap, ht12⟩ := range_fiber_far_pair
    (g := fun x => ty P (f x) s.dir) (B := S.tileSet.image (fun τ => τ s.dir))
    (C := C0) (M := 3 * (m : ℕ)) hmaps hcard hm3
  have hgapz : 3 * (m : ℤ) ≤ (t2 : ℤ) - (t1 : ℤ) := cast_gap_to_int ht12.le hgap
  -- the pair
  obtain ⟨hv1, hd1⟩ := hafter t1 ht1r
  obtain ⟨hv2, hd2⟩ := hafter t2 ht2r
  have hx1 := hfx t1 ht1r
  have hx2 := hfx t2 ht2r
  have ht12z : (t1 : ℤ) < (t2 : ℤ) := cast_nat_lt ht12
  have hij : f t1 < f t2 := by
    apply RepKey.visible_order (fun k => ps P k 0) (fun k => ps P k 1) n hadj hinj htop
      (f t1) (f t2) (hfV t1 ht1r) (hfV t2 ht2r)
    · exact hd1.trans hd2.symm
    · exact column_order_product_positive
        (x1 := ps P (f t1) 0) (x1' := ps P (f t1 + 1) 0)
        (x2 := ps P (f t2) 0) (x2' := ps P (f t2 + 1) 0)
        (A := A) (M := (m : ℤ)) (eps := eps) (r1 := (t1 : ℤ)) (r2 := (t2 : ℤ))
        heps hd1 hx1 hx2 ht12z
  have hfn1 := (hf t1 ht1r).1.1
  have hfn2 := (hf t2 ht2r).1.1
  have hr1 := hcol_range t1 ht1r
  have hr2 := hcol_range t2 ht2r
  -- abscissae of the two tiles
  have hxi : 2 * ps P (f t1) 0 + eps = 2 * (A + 2 * (m : ℤ) + 1 + eps * ((t1 : ℤ) + 1)) + 1 := by
    exact twice_source_of_sum_and_step (x := ps P (f t1) 0) (y := ps P (f t1 + 1) 0)
      (eps := eps) (c := 2 * (A + 2 * (m : ℤ) + 1 + eps * ((t1 : ℤ) + 1)) + 1) hx1 hd1
  have hxj : 2 * ps P (f t2) 0 + eps = 2 * (A + 2 * (m : ℤ) + 1 + eps * ((t2 : ℤ) + 1)) + 1 := by
    exact twice_source_of_sum_and_step (x := ps P (f t2) 0) (y := ps P (f t2 + 1) 0)
      (eps := eps) (c := 2 * (A + 2 * (m : ℤ) + 1 + eps * ((t2 : ℤ) + 1)) + 1) hx2 hd2
  have hxi_lo : 0 ≤ ps P (f t1) 0 ∧ ps P (f t1) 0 < (N : ℤ) * (m : ℤ) := by
    exact short_abscissa_in_simulation_zone
      (x := ps P (f t1) 0)
      (c := A + 2 * (m : ℤ) + 1 + eps * ((t1 : ℤ) + 1))
      (K := (S.tileSet.card : ℤ)) (M := (m : ℤ)) (R := (N : ℤ) * (m : ℤ)) (eps := eps)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) heps hxi hr1.1 hr1.2 hbig
  have hxj_lo : 0 ≤ ps P (f t2) 0 ∧ ps P (f t2) 0 < (N : ℤ) * (m : ℤ) := by
    exact short_abscissa_in_simulation_zone
      (x := ps P (f t2) 0)
      (c := A + 2 * (m : ℤ) + 1 + eps * ((t2 : ℤ) + 1))
      (K := (S.tileSet.card : ℤ)) (M := (m : ℤ)) (R := (N : ℤ) * (m : ℤ)) (eps := eps)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) heps hxj hr2.1 hr2.2 hbig
  have hbi := hband (f t1) hfn1.le hxi_lo.1 hxi_lo.2
  have hbj := hband (f t2) hfn2.le hxj_lo.1 hxj_lo.2
  -- visibility and output direction in MW17 form
  have visible_of : ∀ k, RepKey.Vis (fun k => ps P k 0) (fun k => ps P k 1) n k → Visible P k :=
    fun k hk => visible_of_repkey_vis P n k hlen hk
  have outdir_of : ∀ k, k < n → ps P (k + 1) 0 - ps P k 0 = eps →
      ps P (k + 1) 1 = ps P k 1 → OutputDir P k s.dir :=
    fun k hk h0 h1 => output_dir_of_coordinates P s n k eps hlen hk heps_def hstep1 h0 h1
  have hvisi := hfV t1 ht1r
  have hvisj := hfV t2 ht2r
  have hVi : VSide P s (f t1) := ⟨visible_of _ hvisi, outdir_of _ hfn1 hd1 hvisi.2.1⟩
  have hVj : VSide P s (f t2) := ⟨visible_of _ hvisj, outdir_of _ hfn2 hd2 hvisj.2.1⟩
  have hwin : ∀ tt ∈ Finset.range C0, InWindow S m P s (f tt) := by
    intro tt htt
    have hx := hfx tt htt
    have hb := cast_succ_le_of_mem_range htt
    have hbA : (tt : ℤ) + 1 ≤ A + 1 := hb.trans hC0le
    have hnn : (0 : ℤ) ≤ (tt : ℤ) := by positivity
    have hmid0 : mid2 P (f tt) 0 = ps P (f tt) 0 + ps P (f tt + 1) 0 := rfl
    have hmid : mid2 P (f tt) 0 = ell2 S m + 2 * eps * ((tt : ℤ) + 1) := by
      rw [hmid0, hx, hell]
      ring
    exact in_window_of_midpoint S m P s (f tt) A eps (tt : ℤ) hA heps_def hmid hnn hbA
  have hgluej : HasGlue P (f t2) := has_glue_of_lt_last P hlen hfn2
  refine ⟨f t1, f t2, ⟨hij, hgluej, ?_, ?_, hVi, hVj,
    ⟨s.dir, s.dir, hVi.2, hVj.2, hty⟩, ?_⟩, hwin t1 ht1r, hwin t2 ht2r⟩
  · intro w hw
    have hwL := lowest_of_glueOn w hw
    have hwv := RepKey.lowest_unique _ _ n hadj hinj _ w v hwL hvL
    simpa [hwv] using hv1
  · have hp := pair_horizontal_bounds S m P s (f t1) (f t2) A eps (t1 : ℤ) (t2 : ℤ)
      heps_def hell hxi hxj (by positivity) hgapz
    cases s <;> exact hp
  · exact abs_sub_le_three_mul_of_band (ps P (f t1) 1) (ps P (f t2) 1) (m : ℤ) hbi hbj

/-- The old full-window clearance implies the shorter sampling clearance. -/
theorem lemma_5_8_window_of_clearance.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : 2 * S.tileSet.card * (3 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j ∧ InWindow S m P s i ∧ InWindow S m P s j := by
  have hshort : S.tileSet.card * (6 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ) := by
    nlinarith
  exact lemma_5_8_window_of_short_clearance S htemp N m hshort hEP P hP s hvis

theorem lemma_5_8_window_proof.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j ∧ InWindow S m P s i ∧ InWindow S m P s j := by
  have hm : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast m.pos
  have hbig := window_fits_in_simulation_zone (S.tileSet.card : ℤ) (N : ℤ) (m : ℤ)
    ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1)) (by positivity) hm
    (cast_twenty_bound S.tileSet.card N hN) rfl
  have hclear : 2 * S.tileSet.card * (3 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ) := by
    have hclear' : 2 * (S.tileSet.card * (3 * (m : ℕ) + 1)) + 2 * (m : ℕ) + 3 <
        N * (m : ℕ) := by exact_mod_cast hbig
    simpa only [Nat.mul_assoc] using hclear'
  exact lemma_5_8_window_of_clearance S htemp N m hclear hEP P hP s hvis

/-- The frozen form of Lemma 5.8 (no window). -/
theorem lemma_5_8_proof.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j := by
  obtain ⟨i, j, h, -, -⟩ := lemma_5_8_window_proof S htemp N hN m hEP P hP s hvis
  exact ⟨i, j, h⟩

/-- Seed clearance at doubled abscissa `≥ 4m+1` uses only the seed cage. -/
theorem seedClearOf_of_ge_without_threshold.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (x2 : ℤ) (hx : 4 * (m : ℤ) + 1 ≤ x2) : SeedClearOf S x2 := by
  classical
  intro q hq
  have hcage := hEP.cage q hq
  simp only [scaleInt] at hcage
  have h1 := hcage.2.1
  constructor <;> omega

/-- S17(c): every line at doubled abscissa `≥ 4m+1` clears the seed. -/
theorem seedClearOf_of_ge.{w} {Label : Type w} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (x2 : ℤ) (hx : 4 * (m : ℤ) + 1 ≤ x2) : SeedClearOf S x2 := by
  exact seedClearOf_of_ge_without_threshold S htemp N m hEP x2 hx

end Rep58
end MW17
