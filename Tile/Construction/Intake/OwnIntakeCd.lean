/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.OwnIntakeRet
import Tile.Construction.Intake.OutHeight
import Tile.Construction.Prefix.StationCellBounds

/-! # M4 §2.3: own intake versus CD and the SELECT entry LU; `OwnIntakeClear`

`docs/r5-m4-proof.md` §2.3 line 137, an earlier draft `M4-CLAIMED-PREENTRY.md` §3 ("Winning
intake versus CD and SELECT": PROBE/reset/APEX are low, CHAIN uses its literal
slices, Q6 misses CD independently of its word; the LU site `F(-1,18,1)`).

In lane coordinates of the context's incoming lane:

* CD (`cdLane_of`): a C′/D′ cell is `(c.x, 17+c.y, c.z)` with `c ∈ cellsK K`,
  `K = C-M`; it lies in the slab `y ∈ [13,21]`, `z ∈ [-2,0]`, `x ≤ 32K-1`, and is a
  head cell (`x = 32K-3`, low only below `y = 17`; or `z = 0, y ≥ 20`), a period
  cell (`y ≥ 20`, `x ≥ 32j-33` with `j ≥ 1`) or the tail `(-1, 18|19, 0)`;
* PROBE rows have `z ≤ -7`, reset rows `z ≤ -3` (`complete_cases`);
* CHAIN (`chain_entry`): `32·col + t` for a template cell `t` of a part of the
  literal chain route; the slab cells of each template (`*_slab`) and the
  column of each part (`parts_facts`) separate it from CD (`chain_ne_cd`) and
  from LU (`chain_ne_lu`: only F has cells at `(·,18,1)`, at `x ≥ 30` of column
  `C+1`);
* Q6 (`q6_slab`, from the source station cells): slab cells of the seven odd geometries are at `x ∈
  {2,3,4}`, `y ≤ 19`; none is at `(·,18,1)`.

The finite template facts are single `decide` checks on the fixed source templates
(`chainTmpl`, the seven Q6SER geometries, the C′/D′ head/period/tail pieces),
as `Tile.Construction.Intake.OutHeight.chainTmpl_z_le` and
`Tile.Construction.Native.RegionShallow.qGeoBoxOK_true`.

`ownIntakeClear : OwnIntakeClear` combines these with `Tile.Construction.Intake.OwnIntakeRet`. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.OwnIntakeCd
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.OwnIntakeRet
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-! ## 1. CD in lane coordinates -/

section CD
open Tile.Construction.Return.CdNativeJ

/-- The lane shape of a C′/D′ cell of station `K`. -/
def CdLane (K : ℕ) (X Y Z : ℤ) : Prop :=
  13 ≤ Y ∧ Y ≤ 21 ∧ -2 ≤ Z ∧ Z ≤ 0 ∧ X ≤ 32 * (K : ℤ) - 1 ∧
  ((X = 32 * (K : ℤ) - 3 ∧ (Z = -2 → Y ≤ 17)) ∨
    (Z = 0 ∧ 20 ≤ Y ∧ (X = 32 * (K : ℤ) - 2 ∨ X = 32 * (K : ℤ) - 1)) ∨
    (20 ≤ Y ∧ ∃ j : ℤ, 1 ≤ j ∧
      ((Z = -1 ∧ 32 * j - 32 ≤ X) ∨ (Z = 0 ∧ 32 * j - 33 ≤ X))) ∨
    (X = -1 ∧ Z = 0 ∧ (Y = 18 ∨ Y = 19)))

theorem head_facts : ∀ h ∈ headC,
    (h.1 = -3 ∧ -4 ≤ h.2.1 ∧ h.2.1 ≤ 4 ∧ -2 ≤ h.2.2 ∧ h.2.2 ≤ 0 ∧ (h.2.2 = -2 → h.2.1 ≤ 0)) ∨
      (h.2.2 = 0 ∧ 3 ≤ h.2.1 ∧ h.2.1 ≤ 4 ∧ (h.1 = -2 ∨ h.1 = -1)) := by decide

theorem per_facts : ∀ c ∈ perC, (c.2.1 = 3 ∨ c.2.1 = 4) ∧ -33 ≤ c.1 ∧ c.1 ≤ -1 ∧
    ((c.2.2 = -1 ∧ -32 ≤ c.1) ∨ c.2.2 = 0) := by decide

theorem tail_facts : ∀ c ∈ tailC, c.1 = -1 ∧ c.2.2 = 0 ∧ (c.2.1 = 1 ∨ c.2.1 = 2) := by decide

theorem cdLane_of (K : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) (hc : c ∈ cellsK K) :
    CdLane K c.1 (17 + c.2.1) c.2.2 := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have hf := head_facts h hh
    obtain ⟨x, y, z⟩ := h
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hf ⊢
    rcases hf with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega,
        Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_persC hc
    have hf := per_facts c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hf ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have hj : (j : ℤ) ≤ K := by exact_mod_cast hj2
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨by omega, (j : ℤ), hj1', ?_⟩))⟩
    rcases h4 with ⟨h5, h6⟩ | h5
    · exact Or.inl ⟨h5, by omega⟩
    · exact Or.inr ⟨h5, by omega⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have hf := tail_facts t ht
    obtain ⟨x, y, z⟩ := t
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero, Nat.cast_zero, mul_zero] at hf ⊢
    obtain ⟨h1, h2, h3⟩ := hf
    have hK : (0 : ℤ) ≤ K := by positivity
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

end CD

/-! ## 2. CHAIN templates and parts -/

section Chain
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.ScheduleIdx

/-- The turning points of the chain templates by kind number (`P, F, M, HE, Q, TC, W, HS, X` are
`0 … 8`): the corners of `Tile.Construction.Chain.Chain.chainTurns`. -/
def chainCorners : ℕ → List Tile.Construction.Chain.Chain.Cell
  | 0 => [(-1, 2, 0), (-1, 2, 5), (0, 2, 5), (0, 8, 5), (-1, 8, 5)]
  | 1 => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 18, 9), (30, 18, 1), (32, 18, 1),
      (32, 18, -1), (30, 18, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | 2 => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 19, 9), (30, 19, 0), (31, 19, 0),
      (31, 19, -1), (30, 19, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | 3 => [(-33, 8, 6), (-35, 8, 6), (-35, 8, 11), (-35, 24, 11), (-35, 24, 4), (-35, 25, 4),
      (-31, 25, 4), (-31, 25, -1), (-33, 25, -1), (-33, 18, -1), (-33, 18, -2), (-1, 18, -2),
      (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | 4 => [(-32, 18, -1), (-32, 18, -2), (-1, 18, -2), (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | 5 => [(31, 19, -1), (31, 20, -1), (31, 20, -2), (33, 20, -2), (33, 2, -2), (33, 2, -14),
      (31, 2, -14), (31, 2, -17), (32, 2, -17), (32, 17, -17), (32, 17, -13), (32, 18, -13),
      (31, 18, -13), (31, 16, -13), (31, 16, -17), (-2, 16, -17), (-2, 18, -17), (-2, 18, -16)]
  | 6 => [(30, 18, -15), (30, 19, -15), (30, 19, -14), (31, 19, -14), (31, 19, -16), (29, 19, -16),
      (29, 19, -17), (-2, 19, -17), (-2, 18, -17), (-2, 18, -16)]
  | 7 => [(-3, 18, -16), (-3, 17, -16), (-1, 17, -16), (-1, 17, -14), (-1, 18, -14)]
  | _ => [(-1, 18, -13)]

/-- The number of a chain piece kind. -/
def kindIdx : CKind → ℕ
  | .P => 0
  | .F => 1
  | .M => 2
  | .HE => 3
  | .Q => 4
  | .TC => 5
  | .W => 6
  | .HS => 7
  | .X => 8

theorem kindIdx_lt (k : CKind) : kindIdx k < 9 := by
  cases k <;> simp [kindIdx]

theorem chainTurns_corners (k : CKind) : chainTurns k = chainCorners (kindIdx k) := by
  cases k <;> rfl

/-- A template entry's cell lies on the polyline of its kind's turning points
(`Tile.Construction.Chain.Chain.cellsK_poly`). -/
theorem tmpl_cell {k : CKind} {e : Tile.Construction.Chain.Chain.Entry} (he : e ∈ chainTmpl k) :
    (e.1, e.2.1, e.2.2.1) ∈ Tile.Geometry.Segments.polyline (chainCorners (kindIdx k)) := by
  have h := List.mem_map_of_mem (f := Tile.Construction.Chain.Chain.Entry.cell) he
  rw [← chainTurns_corners, ← cellsK_poly]
  exact h

/-! The slab cells (`y ∈ [13,21]`, `z ∈ [-2,0]`) of each template, read on the polyline of its
turning points (`chainCorners`); the `*_slab` facts for the template entries follow by
`tmpl_cell`. -/

theorem P_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 0),
    ¬(13 ≤ c.2.1 ∧ c.2.1 ≤ 21 ∧ -2 ≤ c.2.2 ∧ c.2.2 ≤ 0) := by
  decide +kernel
theorem W_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 6),
    ¬(13 ≤ c.2.1 ∧ c.2.1 ≤ 21 ∧ -2 ≤ c.2.2 ∧ c.2.2 ≤ 0) := by
  decide +kernel
theorem HS_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 7),
    ¬(13 ≤ c.2.1 ∧ c.2.1 ≤ 21 ∧ -2 ≤ c.2.2 ∧ c.2.2 ≤ 0) := by
  decide +kernel
theorem M_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 2),
    13 ≤ c.2.1 → c.2.1 ≤ 21 → -2 ≤ c.2.2 → c.2.2 ≤ 0 → (c.1 = 30 ∨ c.1 = 31) ∧ c.2.1 ≤ 19 := by
  decide +kernel
theorem Q_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 4),
    13 ≤ c.2.1 → c.2.1 ≤ 21 → -2 ≤ c.2.2 → c.2.2 ≤ 0 →
    18 ≤ c.2.1 ∧ c.2.1 ≤ 19 ∧ c.2.2 ≠ 0 ∧
      (c.2.2 = -1 → (c.1 = -32 ∧ c.2.1 = 18) ∨ (c.1 = 0 ∧ c.2.1 = 19)) := by
  decide +kernel
theorem HE_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 3),
    13 ≤ c.2.1 → c.2.1 ≤ 21 → -2 ≤ c.2.2 → c.2.2 ≤ 0 →
    c.2.2 ≠ 0 ∧ (c.2.2 = -2 → 18 ≤ c.2.1) ∧ (c.2.2 = -1 → c.1 = -33 ∨ (c.1 = 0 ∧ c.2.1 = 19)) := by
  decide +kernel
theorem F_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 1),
    13 ≤ c.2.1 → c.2.1 ≤ 21 → -2 ≤ c.2.2 → c.2.2 ≤ 0 → 30 ≤ c.1 := by
  decide +kernel
theorem TC_turns : ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners 5),
    13 ≤ c.2.1 → c.2.1 ≤ 21 → -2 ≤ c.2.2 → c.2.2 ≤ 0 → 30 ≤ c.1 := by
  decide +kernel

/-- Template slab cells (`y ∈ [13,21]`, `z ∈ [-2,0]`) per kind. -/
theorem P_slab : ∀ e ∈ chainTmpl .P, ¬(13 ≤ e.2.1 ∧ e.2.1 ≤ 21 ∧ -2 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 0) :=
  fun _ he => P_turns _ (tmpl_cell he)
theorem W_slab : ∀ e ∈ chainTmpl .W, ¬(13 ≤ e.2.1 ∧ e.2.1 ≤ 21 ∧ -2 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 0) :=
  fun _ he => W_turns _ (tmpl_cell he)
theorem HS_slab : ∀ e ∈ chainTmpl .HS, ¬(13 ≤ e.2.1 ∧ e.2.1 ≤ 21 ∧ -2 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 0) :=
  fun _ he => HS_turns _ (tmpl_cell he)
theorem M_slab : ∀ e ∈ chainTmpl .M, 13 ≤ e.2.1 → e.2.1 ≤ 21 → -2 ≤ e.2.2.1 → e.2.2.1 ≤ 0 →
    (e.1 = 30 ∨ e.1 = 31) ∧ e.2.1 ≤ 19 :=
  fun _ he => M_turns _ (tmpl_cell he)
theorem Q_slab : ∀ e ∈ chainTmpl .Q, 13 ≤ e.2.1 → e.2.1 ≤ 21 → -2 ≤ e.2.2.1 → e.2.2.1 ≤ 0 →
    18 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ e.2.2.1 ≠ 0 ∧
      (e.2.2.1 = -1 → (e.1 = -32 ∧ e.2.1 = 18) ∨ (e.1 = 0 ∧ e.2.1 = 19)) :=
  fun _ he => Q_turns _ (tmpl_cell he)
theorem HE_slab : ∀ e ∈ chainTmpl .HE, 13 ≤ e.2.1 → e.2.1 ≤ 21 → -2 ≤ e.2.2.1 → e.2.2.1 ≤ 0 →
    e.2.2.1 ≠ 0 ∧ (e.2.2.1 = -2 → 18 ≤ e.2.1) ∧
      (e.2.2.1 = -1 → e.1 = -33 ∨ (e.1 = 0 ∧ e.2.1 = 19)) :=
  fun _ he => HE_turns _ (tmpl_cell he)
theorem F_slab : ∀ e ∈ chainTmpl .F, 13 ≤ e.2.1 → e.2.1 ≤ 21 → -2 ≤ e.2.2.1 → e.2.2.1 ≤ 0 →
    30 ≤ e.1 :=
  fun _ he => F_turns _ (tmpl_cell he)
theorem TC_slab : ∀ e ∈ chainTmpl .TC, 13 ≤ e.2.1 → e.2.1 ≤ 21 → -2 ≤ e.2.2.1 → e.2.2.1 ≤ 0 →
    30 ≤ e.1 :=
  fun _ he => TC_turns _ (tmpl_cell he)

/-- Only F has polyline cells at `(·, 18, 1)`, all at `x ≥ 30`. -/
theorem lu_turns : ∀ n < 9, ∀ c ∈ Tile.Geometry.Segments.polyline (chainCorners n),
    c.2.1 = 18 → c.2.2 = 1 → 30 ≤ c.1 := by
  decide +kernel

/-- Only F has template cells at `(·, 18, 1)`, all at `x ≥ 30`. -/
theorem lu_fact (k : CKind) : ∀ e ∈ chainTmpl k, e.2.1 = 18 → e.2.2.1 = 1 → 30 ≤ e.1 :=
  fun _ he => lu_turns (kindIdx k) (kindIdx_lt k) _ (tmpl_cell he)

theorem mtail_facts : ∀ (i : ℕ) (part : CKind × ℤ), part ∈ mtail i →
    (part.1 = .M ∧ 0 ≤ part.2) ∨ part = (.HE, 1)
  | 0, part, h => by
    simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, le_rfl⟩
    · exact Or.inr rfl
  | i + 1, part, h => by
    simp only [mtail, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl ⟨rfl, by positivity⟩
    · exact mtail_facts i part h

theorem qtail_facts : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ qtail c k →
    (part.1 = .Q ∧ c ≤ part.2) ∨ part = (.TC, c + k - 1)
  | 0, c, part, h => by
    simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, le_rfl⟩
    · right; simp
  | k + 1, c, part, h => by
    simp only [qtail, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl ⟨rfl, le_rfl⟩
    · rcases qtail_facts k (c + 1) part h with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h1, by omega⟩
      · right; rw [h]; push_cast; ring_nf

theorem wtail_facts : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ wtail c k →
    (part.1 = .W ∨ part.1 = .HS) ∧ c - k ≤ part.2
  | 0, c, part, h => by
    simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨Or.inl rfl, by simp⟩
    · exact ⟨Or.inr rfl, by simp⟩
  | k + 1, c, part, h => by
    simp only [wtail, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Or.inl rfl, by push_cast; omega⟩
    · obtain ⟨h1, h2⟩ := wtail_facts k (c - 1) part h
      exact ⟨h1, by push_cast at h2 ⊢; omega⟩

/-- The kinds and columns of the literal chain route. -/
theorem parts_facts (C M : ℕ) (hM : M ≤ C) (part : CKind × ℤ)
    (h : part ∈ (.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M))) :
    part = (.P, (C : ℤ) + 2) ∨ part = (.F, (C : ℤ) + 1) ∨ (part.1 = .M ∧ 0 ≤ part.2) ∨
      part = (.HE, 1) ∨ (part.1 = .Q ∧ 2 ≤ part.2) ∨ part = (.TC, (C : ℤ) + 1) ∨
      ((part.1 = .W ∨ part.1 = .HS) ∧ 0 ≤ part.2) := by
  simp only [List.mem_cons, List.mem_append] at h
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases mtail_facts C part h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases qtail_facts C 2 part h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [h]; congr 1; ring
  · obtain ⟨h1, h2⟩ := wtail_facts M C part h
    have : (M : ℤ) ≤ C := by exact_mod_cast hM
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩)))))

/-- A chain-schedule key is a column-shifted template cell of a route part. -/
theorem chain_entry (C M : ℕ) (e : IdxEntry) (he : e ∈ chainIdx C M) :
    ∃ part ∈ ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
        (mtail C ++ (qtail 2 C ++ wtail C M)) : List (CKind × ℤ)),
      ∃ t ∈ chainTmpl part.1, e.1 = (32 * part.2 + t.1, t.2.1, t.2.2.1) := by
  obtain ⟨part, hp, hpe⟩ := (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainRouteIdx
      _ e).mp he
  unfold chainPieceIdx at hpe
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpe
  refine ⟨part, hp, t, ht, ?_⟩
  simp [addKey, col, Entry.cell]

/-- A chain-schedule key is no CD lane point. -/
theorem chain_ne_cd (C M K : ℕ) (hM : M ≤ C) (hK : K ≤ C) {X Y Z : ℤ}
    (hcd : CdLane K X Y Z) (e : IdxEntry) (he : e ∈ chainIdx C M) : e.1 ≠ (X, Y, Z) := by
  obtain ⟨part, hp, t, ht, heq⟩ := chain_entry C M e he
  rw [heq]
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨hY1, hY2, hZ1, hZ2, hXK, hcase⟩ := hcd
  have hK' : (K : ℤ) ≤ C := by exact_mod_cast hK
  have s1 : 13 ≤ t.2.1 := by omega
  have s2 : t.2.1 ≤ 21 := by omega
  have s3 : -2 ≤ t.2.2.1 := by omega
  have s4 : t.2.2.1 ≤ 0 := by omega
  rcases parts_facts C M hM part hp with h | h | ⟨hk, hc⟩ | h | ⟨hk, hc⟩ | h | ⟨hk, hc⟩
  · subst h; exact P_slab t ht ⟨s1, s2, s3, s4⟩
  · subst h
    have := F_slab t ht s1 s2 s3 s4
    simp only at hx; omega
  · rw [hk] at ht
    obtain ⟨hx1, hy1⟩ := M_slab t ht s1 s2 s3 s4
    rcases hcase with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h2, -⟩ | ⟨h1, -, -⟩ <;> omega
  · subst h
    obtain ⟨hz0, hz2, hz1⟩ := HE_slab t ht s1 s2 s3 s4
    simp only at hx
    rcases hcase with ⟨h1, h1'⟩ | ⟨h1, -, -⟩ | ⟨h2, j, hj, ⟨hj1, hjx⟩ | ⟨hj1, hjx⟩⟩ | ⟨-, h1, -⟩
    · rcases (by omega : t.2.2.1 = -2 ∨ t.2.2.1 = -1) with hzz | hzz
      · have := hz2 hzz; have := h1' (by omega); omega
      · rcases hz1 hzz with h3 | ⟨h3, -⟩ <;> omega
    · omega
    · rcases hz1 (by omega) with h3 | ⟨h3, h4⟩ <;> omega
    · omega
    · omega
  · rw [hk] at ht
    obtain ⟨hy1, hy2, hz0, hz1⟩ := Q_slab t ht s1 s2 s3 s4
    rcases hcase with ⟨h1, h1'⟩ | ⟨h1, -, -⟩ | ⟨h2, -⟩ | ⟨-, h1, -⟩
    · rcases (by omega : t.2.2.1 = -2 ∨ t.2.2.1 = -1) with hzz | hzz
      · have := h1' (by omega); omega
      · rcases hz1 hzz with ⟨h3, -⟩ | ⟨h3, -⟩ <;> omega
    · omega
    · omega
    · omega
  · subst h
    have := TC_slab t ht s1 s2 s3 s4
    simp only at hx; omega
  · rcases hk with hk | hk <;> rw [hk] at ht
    · exact W_slab t ht ⟨s1, s2, s3, s4⟩
    · exact HS_slab t ht ⟨s1, s2, s3, s4⟩

/-- A chain-schedule key is not the LU lane point `(-1,18,1)`. -/
theorem chain_ne_lu (C M : ℕ) (hM : M ≤ C) (e : IdxEntry) (he : e ∈ chainIdx C M) :
    e.1 ≠ (-1, 18, 1) := by
  obtain ⟨part, hp, t, ht, heq⟩ := chain_entry C M e he
  rw [heq]
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  have h30 := lu_fact part.1 t ht hy hz
  have hcol : 0 ≤ part.2 := by
    rcases parts_facts C M hM part hp with h | h | ⟨-, hc⟩ | h | ⟨-, hc⟩ | h | ⟨-, hc⟩ <;>
      first | (subst h; simp only; positivity) | (subst h; simp only; norm_num) | omega
  omega

end Chain

/-! ## 3. Q6 geometries and the complete P5 chronology -/

section Sched
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Probe.Word (val rowWord probeWord)
open Tile.Construction.Probe.RowFrame (rowParity probeTail)

/-- Slab cells of the seven odd Q6SER geometries are at `x ∈ {2,3,4}`, `y ≤ 19`; no cell
is at `(·,18,1)` (the source station cells,
`Tile.Construction.Prefix.StationCellBounds.qgeom_cell`). -/
theorem q6_slab {g : ℕ} (hg : g < 7) {u : Position 3} (hu : u ∈ qgeom g) :
    (13 ≤ u 1 → u 1 ≤ 21 → -2 ≤ u 2 → u 2 ≤ 0 → (u 0 = 2 ∨ u 0 = 3 ∨ u 0 = 4) ∧ u 1 ≤ 19) ∧
      ¬(u 1 = 18 ∧ u 2 = 1) := by
  obtain ⟨-, -, -, -, -, hslab, h18⟩ := Tile.Construction.Prefix.StationCellBounds.qgeom_cell hg hu
  refine ⟨fun h1 h2 h3 h4 => ?_, h18⟩
  obtain ⟨hx0, hx1, hy⟩ := hslab h1 h2 h3 h4
  exact ⟨by omega, hy⟩

/-- A complete-chronology key is a CHAIN key or has `z ≤ -3` (PROBE rows `z ≤ -7`,
reset rows `z ≤ -3`). -/
theorem complete_cases (C M : ℕ) (ds : List Bool) (e : IdxEntry)
    (he : e ∈ completeScheduleIdx C M ds) : e ∈ chainIdx C M ∨ e.1.2.2 ≤ -3 := by
  rcases (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_complete C M ds e).mp he with
      hChain | ⟨row, hrow, hProbe⟩ | ⟨row, hrow, hReset⟩
  · exact Or.inl hChain
  · have hb := probePassIdx_bound (rowParity row) (rowOffsetKey C M ds row)
      pInitial (probeWord (rowWord ds row)) e hProbe
    simp only [rowOffsetKey] at hb
    right; omega
  · simp only [Tile.Construction.Chain.ProbeTailScheduleEntryPieces.resetAbs, shiftEntries,
      List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := Tile.Construction.Intake.OutHeight.reset_z_le (rowParity row)
        (probeTail ds row).length u hu
    simp only [addKey, rowOffsetKey]
    right; omega

end Sched

/-! ## 4. Lane intake sites -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The lane shape of an own Q6/CHAIN/PROBE/reset site. -/
def IntakeLane (n : ℕ) (q : Position 3) : Prop :=
  (∃ e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n),
      e.1 = (q 0, q 1, q 2)) ∨ q 2 ≤ -3 ∨
    ∃ g < 7, ∃ u ∈ Tile.Construction.Prefix.Q6serGen.qgeom g, ∃ j : ℕ, q 0 = u 0 + 32 * (j : ℤ) ∧
        q 1 = u 1 ∧ q 2 = u 2

/-- An intake lane point is no CD lane point. -/
theorem intakeLane_ne_cd (n : ℕ) {q : Position 3} (hq : IntakeLane n q)
    (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    ¬(q 0 = c.1 ∧ q 1 = 17 + c.2.1 ∧ q 2 = c.2.2) := by
  rintro ⟨h0, h1, h2⟩
  have hcd := cdLane_of _ c hc
  have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  rcases hq with ⟨e, he, hep⟩ | hz | ⟨g, hg, u, hu, j, hx, hy, hz⟩
  · apply chain_ne_cd _ _ _ hM (Nat.sub_le _ _) hcd e he
    rw [hep, h0, h1, h2]
  · obtain ⟨-, -, hZ, -⟩ := hcd
    omega
  · obtain ⟨hY1, hY2, hZ1, hZ2, -, hcase⟩ := hcd
    obtain ⟨hs, -⟩ := q6_slab hg hu
    obtain ⟨hux, huy⟩ := hs (by omega) (by omega) (by omega) (by omega)
    have hj : (0 : ℤ) ≤ j := by positivity
    rcases hcase with ⟨hX, -⟩ | ⟨-, hY, -⟩ | ⟨hY, -⟩ | ⟨hX, -, -⟩ <;> omega

/-- An intake lane point is not the LU lane point `(-1,18,1)`. -/
theorem intakeLane_ne_lu (n : ℕ) {q : Position 3} (hq : IntakeLane n q) :
    ¬(q 0 = -1 ∧ q 1 = 18 ∧ q 2 = 1) := by
  rintro ⟨h0, h1, h2⟩
  rcases hq with ⟨e, he, hep⟩ | hz | ⟨g, hg, u, hu, j, hx, hy, hz⟩
  · apply chain_ne_lu _ _ (Tile.Construction.Model.PayloadScale.r5M_le_r5C n) e he
    rw [hep, h0, h1, h2]
  · omega
  · exact (q6_slab hg hu).2 ⟨by omega, by omega⟩

section Roles
open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- Every cell of a typed odd Q6 station piece on a delivered word lies in one of
the seven geometries. -/
theorem q6_piece_geom {d0 d1 mark : Bool} {c : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    ∃ g < 7, m.1 ∈ qgeom g := by
  subst hword
  have hst := mem_stations_get Tile.Construction.Prefix.PrefixReader.q6serDriver qInitial _ j hj
  have hpos := Tile.Construction.Passes.Lift.SemanticDeliveredGeometry.delivered_station_positions
    d0 d1 mark c fs body ds hfs _ hst
  dsimp only at hpos
  have hstate : q6StateBefore (Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c
      fs body ds) j =
      sourceState (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take
            j)) := by
    unfold q6StateBefore
    rw [← sourceState_qInitial]
    exact q6Run_sourceState _ _
  rw [hstate] at hm
  unfold q6SourcePiece at hm
  rw [if_pos rfl] at hm
  obtain ⟨qt,hqt,rfl⟩ := List.mem_map.mp hm
  have hmem : qt.1 ∈ (Tile.Construction.Prefix.Station.stationPiece true
      (sourceState (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take
            j)))
      ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
          ⟨j,hj⟩)).map Prod.fst :=
    List.mem_map_of_mem hqt
  have hmem2 := (congrArg (fun l => qt.1 ∈ l) hpos).mp hmem
  exact ⟨_, (Tile.Construction.Model.ServiceSeam.geo_odd _ _).1, hmem2⟩

theorem q6_lane (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    ∃ q : Position 3, (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 = context.place q ∧ IntakeLane code.tiles.length q := by
  show ∃ q, ((context.q6Moves column).get index).1 = _ ∧ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨g, hg, hu⟩ := q6_piece_geom context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  refine ⟨_, rfl, Or.inr (Or.inr ⟨g, hg, mv.1, hu, column.val, ?_, c1, c2⟩)⟩
  rw [c0]

theorem chain_lane (context : ReceiverContext code) (index : Fin context.chainMoves.length) :
    ∃ q : Position 3, (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.chain index)).1 = context.place q ∧ IntakeLane code.tiles.length q := by
  show ∃ q, (context.chainMoves.get index).1 = _ ∧ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map
        Prod.fst := List.mem_map_of_mem hmv
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  refine ⟨_, rfl, Or.inl ⟨e, he, ?_⟩⟩
  rw [hpt]
  simp

theorem completeS_lane (n : ℕ) {S : System 3 String} {s : Fin 4} {pl : S.Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n) (Tile.Construction.Seed.MacroSeedWord.seedProbe
          n)) :
    IntakeLane n pl.position := by
  have hp := List.mem_map_of_mem (f := fun pl : S.Placement => pl.position) hmem
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Native.ProbeTailLawU.refP5] at hp
  obtain ⟨pl0, hpl0, hpos⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _
      hpl0
  obtain ⟨e, he, hek⟩ := List.mem_map.mp hcell
  rw [hpos] at hek
  rcases complete_cases _ _ _ e he with hc | hz
  · exact Or.inl ⟨e, hc, by rw [hek]; rfl⟩
  · right; left
    rw [hek] at hz
    exact hz

theorem probe_lane (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    ∃ q : Position 3, (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.probe row index)).1 = context.place q ∧ IntakeLane code.tiles.length q := by
  show ∃ q, ((context.probeMoves hcode hseed row).get index).1 = _ ∧ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, receiverHeight_eq] at h
    rw [context.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
    show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
        context.probe_eq,
    receiverProbe_eq] at hmem
  exact ⟨_, rfl, completeS_lane _ hmem⟩

theorem reset_lane (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    ∃ q : Position 3, (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.reset row index)).1 = context.place q ∧ IntakeLane code.tiles.length q := by
  show ∃ q, ((context.resetMoves hcode hseed row).get index).1 = _ ∧ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only [ReceiverContext.C, ReceiverContext.M, receiverC_eq, receiverM_eq, context.probe_eq,
    receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, receiverHeight_eq] at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  exact ⟨_, rfl, completeS_lane _ hmem⟩

end Roles

/-- **Own Q6/CHAIN/PROBE/reset sites miss every CD site and the LU site.** -/
theorem laneIntake_clear (context : ReceiverContext code) (q : Position 3)
    (hq : IntakeLane code.tiles.length q) :
    (∀ index : Fin (context.cdMoves hcode hseed).length,
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 ≠
        context.place q) ∧
      ∀ lu : SelectStationRole, IsEntryRole hcode hseed context lu →
        lu.position ≠ context.place q := by
  refine ⟨fun index => ?_, fun lu hlu => ?_⟩
  · obtain ⟨c, hc, he⟩ := cd_site context index
    rw [he]
    intro h
    obtain ⟨h0, h1, h2⟩ := place_coords context h
    have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
            Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
      have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
      exact_mod_cast this
    obtain ⟨x, y, z⟩ := c
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Checker.TreeStock.pos] at h0 h1 h2
    exact intakeLane_ne_cd _ hq _ hc ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  · rw [lu_lane context lu hlu]
    intro h
    obtain ⟨h0, h1, h2⟩ := place_coords context h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    exact intakeLane_ne_lu _ hq ⟨h0.symm, h1.symm, h2.symm⟩

/-- **`OwnIntakeClear`**: the own intake roles and the claim of `c` miss every
RET/CD site and the LU site. -/
theorem ownIntakeClear : OwnIntakeClear code hcode hseed := by
  intro st placements run raw ancestry _ child c _ _ _ r' hr'
  have lane : ∀ q : Position 3, r'.move.1 = c.place q → IntakeLane code.tiles.length q →
      (∀ r : ReceiverRole hcode hseed c, IsRetCd r → r.move.1 ≠ r'.move.1) ∧
        ∀ lu : SelectStationRole, IsEntryRole hcode hseed c lu → lu.position ≠ r'.move.1 := by
    intro q hq hl
    obtain ⟨hcd, hlu⟩ := laneIntake_clear c q hl
    refine ⟨fun r hr => ?_, fun lu h => hq ▸ hlu lu h⟩
    cases r with
    | ret index => exact own_ret_clear c r' hr' index
    | cd index => exact hq ▸ hcd index
    | _ => exact hr.elim
  cases r' with
  | q6 column index =>
    obtain ⟨q, hq, hl⟩ := q6_lane c column index; exact lane q hq hl
  | chain index =>
    obtain ⟨q, hq, hl⟩ := chain_lane c index; exact lane q hq hl
  | probe row index =>
    obtain ⟨q, hq, hl⟩ := probe_lane c row index; exact lane q hq hl
  | reset row index =>
    obtain ⟨q, hq, hl⟩ := reset_lane c row index; exact lane q hq hl
  | apex index => exact apexClaim_clear c _ (Or.inl ⟨index, rfl⟩)
  | claim => exact apexClaim_clear c _ (Or.inr rfl)
  | ret _ => exact (hr' trivial).elim
  | cd _ => exact (hr' trivial).elim

end
end Tile.Construction.Intake.OwnIntakeCd

#print axioms Tile.Construction.Intake.OwnIntakeCd.cdLane_of
#print axioms Tile.Construction.Intake.OwnIntakeCd.chain_ne_cd
#print axioms Tile.Construction.Intake.OwnIntakeCd.chain_ne_lu
#print axioms Tile.Construction.Intake.OwnIntakeCd.q6_slab
#print axioms Tile.Construction.Intake.OwnIntakeCd.complete_cases
#print axioms Tile.Construction.Intake.OwnIntakeCd.laneIntake_clear
#print axioms Tile.Construction.Intake.OwnIntakeCd.ownIntakeClear
