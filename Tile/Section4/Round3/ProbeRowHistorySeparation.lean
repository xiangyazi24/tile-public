/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowLedger
public import Tile.Section4.Round3.ProbeRowTransport
public import Tile.Section4.Round3.Q6serGen.ProbeLedgerSeparation

@[expose] public section


/-!
# Separation of actual PROBE row and reset effects from later vacancies

The geometry certificates are lifted to the schedules used by `probeEffect`,
`resetEffectAt`, `Driver.cutVacant`, and `resetNeedAt`.  No separation premise
is supplied by a caller.  Local geometry classes retain their actual column
ranges; in particular, a middle reset column cannot be the final column.

The pairwise lemmas here concern row/reset history in `rowOffset`.  The
initial chain needs its separate word-length coupling.  These internal
separations hold independently of that coupling, and do not certify the
initial ledger or occupied-needs producers.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowHistorySeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.PassDriverChain Tile.Section4.Round3.PassDriverProbe
open Tile.Section4.Round3.PassDriverProbeReset Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame Tile.Section4.Round3.ProbeRowLedger
open Tile.Section4.Round3.ProbeRowTransport Tile.Section4.Round3.ProbeRowReset
open Tile.Section4.Round3.Q6serGen.ProbeLedgerSeparation
open Tile.Section4.Round3.ProbeRowChain
open Tile.Section4.Round3.ProbeGuideProducer (pgeoOf_lt)

/-! ## Exact schedule cells and finite geometry classes -/

/-- A materialized probe cut asks for its scheduled cells and its final
handoff.  This adapter uses the driver's actual station list. -/
theorem cutVacant_cases (D : Driver 3 Label) (S : System 3 Label)
    (s : D.State) (b : Bool) (w : List Bool) (q : Position 3)
    (hq : q ∈ D.cutVacant s b w) :
    (∃ pl ∈ D.passSchedule S s (b :: w), q = pl.position) ∨ q = (D.finalExit s b w).1 := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨localMove, hlocal, rfl⟩ := List.mem_map.mp hmove
    left
    refine ⟨Move.toPlacement S (translateMove (D.origin t.2.2.length) localMove), ?_, heq.symm⟩
    exact (D.mem_passSchedule S s (b :: w) _).mpr ⟨t, ht, localMove, hlocal, rfl⟩
  · exact Or.inr (Finset.mem_singleton.mp hq)

/-- An absolute probe placement is one of eight geometry classes at a
station column between the first station and the final station. -/
theorem probe_schedule_cell (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    ∃ j : ℕ, j ≤ (probeTail ds i).length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g,
      pl.position = Position.translate (rowOffset n m ds i) (cp (-(j : ℤ)) c) := by
  change pl ∈ ((probeDriver (rowParity i)).offset (rowOffset n m ds i)).passSchedule
    S pInitial (true :: probeTail ds i) at hpl
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_passSchedule] at hpl
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨j, hj, g, c, hc, heq⟩ :=
    probe_placement S (rowParity i) pInitial (true :: probeTail ds i) pl₀ hpl₀
  refine ⟨j, by simpa only [List.length_cons, Nat.lt_succ_iff] using hj, g, c, hc, ?_⟩
  simpa only [shiftPlacement, heq]

/-- Read a probe effect cell back into its actual station geometry. -/
theorem probe_effect_cell (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (q : Position 3) (hq : q ∈ (probeEffect S n m ds i).mayWrite) :
    ∃ j : ℕ, j ≤ (probeTail ds i).length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g,
      q = Position.translate (rowOffset n m ds i) (cp (-(j : ℤ)) c) := by
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact probe_schedule_cell S n m ds i pl hpl

/-- The station-preserving version of `probe_schedule_cell`, needed to show
that the next station reads the output of the same-column predecessor. -/
theorem probe_schedule_station (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    ∃ t ∈ (probeDriver (rowParity i)).stations pInitial (true :: probeTail ds i),
      ∃ c ∈ pgCells (pgeoOf (rowParity i) t.1 t.2.1),
        pl.position = Position.translate (rowOffset n m ds i) (cp (-(t.2.2.length : ℤ)) c) := by
  change pl ∈ ((probeDriver (rowParity i)).offset (rowOffset n m ds i)).passSchedule
    S pInitial (true :: probeTail ds i) at hpl
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_passSchedule] at hpl
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨t, ht, c, hc, heq⟩ :=
    row_placement S (rowParity i) pInitial (true :: probeTail ds i) pl₀ hpl₀
  refine ⟨t, ht, c, hc, ?_⟩
  simpa only [shiftPlacement, heq]

/-- The final handoff has a fixed local cell, independently of the final
automaton state.  It belongs to cut vacancy and is not a row write. -/
theorem row_final_position (n m : ℕ) (ds : List Bool) (i : ℕ) :
    ((rowDriver n m ds i).finalExit pInitial true (probeTail ds i)).1 =
      Position.translate (rowOffset n m ds i) (cp 0 (31, 2, 0)) := by
  change (((probeDriver (rowParity i)).offset (rowOffset n m ds i)).finalExit
    pInitial true (probeTail ds i)).1 = _
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_finalExit, cp_zero]
  rfl

/-- Actual reset class locations.  Classes 0 and 1 are at the final column;
class 2 is strictly west; classes 3 and 4 are at the first column. -/
def resetColumn (r k : ℕ) (a : ℤ) : Prop :=
  -(r : ℤ) ≤ a ∧ a ≤ 0 ∧
    (k = 0 ∨ k = 1 → a = 0) ∧
    (k = 2 → a < 0) ∧
    (k = 3 ∨ k = 4 → a = -(r : ℤ))

/-- Every reset placement belongs to one of its four write classes, with
the column restrictions derived from `resetSchedule`, not assumed. -/
theorem reset_schedule_cell (S : System 3 Label) (p : Parity) (r : ℕ)
    (pl : S.Placement) (hpl : pl ∈ resetSchedule S p r) :
    ∃ k : Fin 4, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ pl.position = cp a c := by
  rcases List.mem_append.mp hpl with hpl | hpl
  · rcases List.mem_append.mp hpl with hpl | hpl
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl hpl
      exact ⟨0, 0, Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hpl
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        subst j
        simp [resetColumn]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        norm_num [resetColumn] <;> omega
  · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hpl
    exact ⟨3, -(r : ℤ), Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩

/-- Read a translated reset effect cell back into its actual write class. -/
theorem reset_effect_cell (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetEffectAt S v p r).mayWrite) :
    ∃ k : Fin 4, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ q = Position.translate v (cp a c) := by
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨k, a, c, hc, ha, heq⟩ := reset_schedule_cell S p r pl₀ hpl₀
  exact ⟨k, a, c, hc, ha, congrArg (Position.translate v) heq⟩

/-- Required reset vacancies are its four schedule classes and the fifth
class containing the unplaced exit.  The exit remains at the first column. -/
theorem reset_need_cell (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetNeedAt S v p r).vacant) :
    ∃ k : Fin 5, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ q = Position.translate v (cp a c) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨k, a, c, hc, ha, heq⟩ := reset_effect_cell S v p r q hq
    exact ⟨⟨k.val, by omega⟩, a, c, hc, ha, heq⟩
  · have heq := Finset.mem_singleton.mp hq
    exact ⟨4, -(r : ℤ), (nextLu p).cell, List.mem_singleton_self _,
      by simp [resetColumn], heq⟩

/-! ## Every gap of at least two generations -/

/-- The absolute y coordinate of a template cell in row `i`. -/
theorem row_cell_y (n m : ℕ) (ds : List Bool) (i : ℕ) (a : ℤ) (c : Cell) :
    Position.translate (rowOffset n m ds i) (cp a c) 1 =
      17 * ((i : ℤ) + 1) + c.2.1 := by
  simp [Position.translate_apply, rowOffset, cp, cellPos, addCell, col, pos]

/-- A scheduled probe cell lies in its row's translated y interval. -/
theorem probe_schedule_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    17 * ((i : ℤ) + 1) - 1 ≤ pl.position 1 ∧
      pl.position 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨j, _, g, c, hc, hpos⟩ := probe_schedule_cell S n m ds i pl hpl
  have h := probe_y_bounds g c hc
  rw [hpos, row_cell_y]
  omega

/-- Every possible probe write has the certified absolute y bounds. -/
theorem probe_effect_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (q : Position 3) (hq : q ∈ (probeEffect S n m ds i).mayWrite) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact probe_schedule_y S n m ds i pl hpl

/-- The probe cut's vacancies include its final handoff, whose local y is 2. -/
theorem probe_need_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (q : Position 3)
    (hq : q ∈ (rowDriver n m ds i).cutVacant pInitial true (probeTail ds i)) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  rcases cutVacant_cases (rowDriver n m ds i) S pInitial true (probeTail ds i) q hq with
    ⟨pl, hpl, rfl⟩ | hq
  · exact probe_schedule_y S n m ds i pl hpl
  · have hfinal : ((rowDriver n m ds i).finalExit pInitial true (probeTail ds i)).1 =
        Position.translate (rowOffset n m ds i) (pos 31 2 0) := by
      change (((probeDriver (rowParity i)).offset (rowOffset n m ds i)).finalExit
        pInitial true (probeTail ds i)).1 = _
      set_option backward.isDefEq.respectTransparency false in
        rw [offset_finalExit]
      rfl
    rw [hq, hfinal]
    simp [Position.translate_apply, rowOffset, pos] <;> omega

/-- Every possible reset write has the certified absolute y bounds. -/
theorem reset_effect_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i r : ℕ)
    (q : Position 3)
    (hq : q ∈ (resetEffectAt S (rowOffset n m ds i) (rowParity i) r).mayWrite) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨k, a, c, hc, _, heq⟩ := reset_effect_cell S _ _ _ q hq
  have h := reset_y_bounds (rowParity i) ⟨k.val, by omega⟩ c hc
  rw [heq, row_cell_y]
  omega

/-- Every reset vacancy, including the reset exit, has the y bounds. -/
theorem reset_need_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i r : ℕ)
    (q : Position 3)
    (hq : q ∈ (resetNeedAt S (rowOffset n m ds i) (rowParity i) r).vacant) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨k, a, c, hc, _, heq⟩ := reset_need_cell S _ _ _ q hq
  have h := reset_y_bounds (rowParity i) k c hc
  rw [heq, row_cell_y]
  omega

/-- Probe writes cannot meet a probe vacancy two or more rows later. -/
theorem probe_probe_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := probe_effect_y S n m ds i q hp
  have hq' := probe_need_y S n m ds j q hq
  omega

/-- Probe writes cannot meet a reset vacancy two or more rows later. -/
theorem probe_reset_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := probe_effect_y S n m ds i q hp
  have hq' := reset_need_y S n m ds j _ q hq
  omega

/-- Reset writes cannot meet a probe vacancy two or more rows later. -/
theorem reset_probe_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := reset_effect_y S n m ds i _ q hp
  have hq' := probe_need_y S n m ds j q hq
  omega

/-- Reset writes cannot meet a reset vacancy two or more rows later. -/
theorem reset_reset_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := reset_effect_y S n m ds i _ q hp
  have hq' := reset_need_y S n m ds j _ q hq
  omega

/-! ## The next reset -/

/-- One absolute row translation is exactly the local `upCell` operation. -/
theorem row_cell_succ (n m : ℕ) (ds : List Bool) (i : ℕ) (a : ℤ) (c : Cell) :
    Position.translate (rowOffset n m ds (i + 1)) (cp a c) =
      Position.translate (rowOffset n m ds i) (cp a (ProbeRowChain.upCell c)) := by
  rw [rowOffset_succ]
  funext z
  fin_cases z <;>
    simp [Position.translate_apply, cp, cellPos, addCell, col, ProbeRowChain.upCell, pos] <;> ring

/-- The source station interval and the actual reset class imply precisely
the offset condition consumed by the finite probe/reset certificate. -/
theorem probe_reset_columns {r j k : ℕ} {b : ℤ} (hj : j ≤ r)
    (hb : resetColumn r k b) : probeResetColumns k (b - -(j : ℤ)) = true := by
  unfold probeResetColumns
  split_ifs with h0 h34
  · have := hb.2.2.1 (Or.inl h0)
    simp only [decide_eq_true_eq]
    omega
  · have := hb.2.2.2.2 h34
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- The two actual reset class locations imply the finite reset/reset
certificate's restrictions; they exclude the intentional cap overlaps. -/
theorem reset_reset_columns {r k k' : ℕ} {a b : ℤ}
    (ha : resetColumn r k a) (hb : resetColumn r k' b) :
    resetResetColumns k k' (b - a) = true := by
  unfold resetResetColumns
  split_ifs with h20 h3
  · have ha' := ha.2.2.2.1 h20.1
    have hb' := hb.2.2.1 (Or.inl h20.2)
    simp only [decide_eq_true_eq]
    omega
  · have ha' := ha.2.2.2.2 (Or.inl h3.1)
    have hb' := hb.1
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- A probe's actual writes miss every required vacancy of the next reset.
Both schedules have the same width by `probeTail_length_succ`. -/
theorem probe_next_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds (i + 1)) (rowParity (i + 1))
        (probeTail ds (i + 1)).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨j, hj, g, c, hc, hp⟩ := probe_effect_cell S n m ds i q hp
  obtain ⟨k, b, d, hd, hb, hq⟩ := reset_need_cell S _ _ _ q hq
  have hb' : resetColumn (probeTail ds i).length k b := by
    simpa only [probeTail_length_succ] using hb
  have heq := hp.symm.trans hq
  rw [row_cell_succ] at heq
  have heq' := Position.translate_injective (rowOffset n m ds i) heq
  exact sepX_sound (probe_next_reset_sep (rowParity (i + 1)) g k) hc
    (List.mem_map.mpr ⟨d, hd, rfl⟩) (probe_reset_columns hj hb') heq'

/-- A reset's actual writes miss the following reset's schedule and exit.
The earlier handoff is excluded from the effect, as required by the ledger. -/
theorem reset_next_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      (resetNeedAt S (rowOffset n m ds (i + 1)) (rowParity (i + 1))
        (probeTail ds (i + 1)).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨k, a, c, hc, ha, hp⟩ := reset_effect_cell S _ _ _ q hp
  obtain ⟨k', b, d, hd, hb, hq⟩ := reset_need_cell S _ _ _ q hq
  have hb' : resetColumn (probeTail ds i).length k' b := by
    simpa only [probeTail_length_succ] using hb
  have heq := hp.symm.trans hq
  rw [row_cell_succ] at heq
  have heq' := Position.translate_injective (rowOffset n m ds i) heq
  exact sepX_sound (reset_next_reset_sep (rowParity i) (rowParity (i + 1)) k k') hc
    (List.mem_map.mpr ⟨d, hd, rfl⟩) (reset_reset_columns ha hb') heq'

/-- The existing same-row probe/reset certificates apply to each actual
reset class; the head certificate includes the reset exit. -/
theorem probe_same_reset_cell_ne (p : Parity) (r : ℕ) (g : Fin 8) (j : ℕ)
    (hj : j ≤ r) (c : Cell) (hc : c ∈ pgCells g) (k : Fin 5) (b : ℤ)
    (d : Cell) (hd : d ∈ resetClassCells p k) (hb : resetColumn r k b) :
    cp (-(j : ℤ)) c ≠ cp b d := by
  have hcol := probe_reset_columns hj hb
  fin_cases k
  · apply sepX_sound (probe_sep_tail p g) hc hd
    simpa [probeResetColumns] using hcol
  · exact sepX_sound (probe_sep_col p true g) hc hd rfl
  · exact sepX_sound (probe_sep_col p false g) hc hd rfl
  · have hd' : d ∈ headCells p := by
      change d ∈ (resetHead p ++ [nextLu p]).map Entry.cell
      rw [List.map_append, List.mem_append]
      exact Or.inl hd
    apply sepX_sound (probe_sep_head p g) hc hd'
    simpa [probeResetColumns] using hcol
  · have hd' : d ∈ headCells p := by
      change d ∈ (resetHead p ++ [nextLu p]).map Entry.cell
      rw [List.map_append, List.mem_append]
      exact Or.inr hd
    apply sepX_sound (probe_sep_head p g) hc hd'
    simpa [probeResetColumns] using hcol

/-- A probe's writes miss the required vacancies of the reset in its own
generation.  The proof uses the exact reset schedule and exit. -/
theorem probe_same_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨j, hj, g, c, hc, hp⟩ := probe_effect_cell S n m ds i q hp
  obtain ⟨k, b, d, hd, hb, hq⟩ := reset_need_cell S _ _ _ q hq
  exact probe_same_reset_cell_ne (rowParity i) _ g j hj c hc k b d hd hb
    (Position.translate_injective (rowOffset n m ds i) (hp.symm.trans hq))

/-! ## The next probe row, including its final handoff -/

/-- Every nonempty field remains nonempty, so the word written by row `i`
is precisely the input of row `i+1`.  No artificial read-bit premise is used. -/
theorem prun_row_word (ds : List Bool) (hds : ds ≠ []) (i : ℕ) :
    (prun pInitial (true :: probeTail ds i)).1 = true :: probeTail ds (i + 1) := by
  have hne : rowWord ds i ≠ [] := by
    intro heq
    have hl := rowWord_length ds i
    rw [heq, List.length_nil] at hl
    exact hds (List.length_eq_zero_iff.mp hl.symm)
  change (prun pInitial (probeWord (rowWord ds i))).1 = probeWord (rowWord ds (i + 1))
  rw [probe_pass_word _ hne]
  rfl

/-- A reset cell misses each next-row geometry at the actual station column.
The four finite cases reuse the existing one-row chain certificates. -/
theorem reset_next_probe_cell_ne (p : Parity) (r : ℕ) (k : Fin 4) (a : ℤ)
    (c : Cell) (hc : c ∈ resetClassCells p k) (ha : resetColumn r k a)
    (g : Fin 8) (j : ℕ) (hj : j ≤ r) (d : Cell) (hd : d ∈ pgCells g) :
    cp a c ≠ cp (-(j : ℤ)) (upCell d) := by
  have hd' : upCell d ∈ upCells g := List.mem_map.mpr ⟨d, hd, rfl⟩
  fin_cases k
  · apply sepX_sound (sep_tail_next p g) hc hd'
    have ha' := ha.2.2.1 (Or.inl rfl)
    simp only [decide_eq_true_eq]
    omega
  · apply sepX_sound (sep_colFirst_next p g) hc hd'
    have ha' := ha.2.2.1 (Or.inr rfl)
    simp only [decide_eq_true_eq]
    omega
  · exact sepX_sound (sep_colMid_next p g) hc hd' rfl
  · apply sepX_sound (sep_head_next p g) hc hd'
    have ha' := ha.2.2.2.2 (Or.inl rfl)
    simp only [decide_eq_true_eq]
    omega

/-- Reset writes miss the next row's final handoff.  The middle-column
exception is excluded by the strict westward column bound. -/
theorem reset_next_final_cell_ne (p : Parity) (r : ℕ) (k : Fin 4) (a : ℤ)
    (c : Cell) (hc : c ∈ resetClassCells p k) (ha : resetColumn r k a) :
    cp a c ≠ cp 0 finalCell := by
  fin_cases k
  · exact sepX_sound (sep_tail_final p) hc (List.mem_singleton_self _) rfl
  · exact sepX_sound (sep_colFirst_final p) hc (List.mem_singleton_self _) rfl
  · apply sepX_sound (sep_colMid_final p) hc (List.mem_singleton_self _)
    apply bne_iff_ne.mpr
    have ha' := ha.2.2.2.1 rfl
    omega
  · exact sepX_sound (sep_head_final p) hc (List.mem_singleton_self _) rfl

/-- The reset's actual writes miss all successor-probe vacancies, including
the handoff.  The cap and parent produced by the reset are occupied needs. -/
theorem reset_next_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      ((rowDriver n m ds (i + 1)).cutVacant pInitial true (probeTail ds (i + 1))) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨k, a, c, hc, ha, hp⟩ := reset_effect_cell S _ _ _ q hp
  rcases cutVacant_cases (rowDriver n m ds (i + 1)) S pInitial true
    (probeTail ds (i + 1)) q hq with ⟨pl, hpl, hq⟩ | hq
  · obtain ⟨j, hj, g, d, hd, hpos⟩ := probe_schedule_cell S n m ds (i + 1) pl hpl
    have hj' : j ≤ (probeTail ds i).length := by
      simpa only [probeTail_length_succ] using hj
    have heq := hp.symm.trans (hq.trans hpos)
    rw [row_cell_succ] at heq
    exact reset_next_probe_cell_ne (rowParity i) _ k a c hc ha g j hj' d hd
      (Position.translate_injective (rowOffset n m ds i) heq)
  · rw [row_final_position, row_cell_succ] at hq
    change q = Position.translate (rowOffset n m ds i) (cp 0 finalCell) at hq
    exact reset_next_final_cell_ne (rowParity i) _ k a c hc ha
      (Position.translate_injective (rowOffset n m ds i) (hp.symm.trans hq))

/-- Probe writes miss successor-probe vacancies.  At a shared station column,
`stations_align` proves the next read equals the earlier write; at different
columns the finite geometry certificate needs no bit restriction. -/
theorem probe_next_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hds : ds ≠ []) (i : ℕ) :
    Disjoint (probeEffect S n m ds i).mayWrite
      ((rowDriver n m ds (i + 1)).cutVacant pInitial true (probeTail ds (i + 1))) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  rcases cutVacant_cases (rowDriver n m ds (i + 1)) S pInitial true
    (probeTail ds (i + 1)) q hq with ⟨pl, hpl, hq⟩ | hq
  · obtain ⟨pl₀, hpl₀, hpos₀⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨t₀, ht₀, c, hc, hcpos⟩ := probe_schedule_station S n m ds i pl₀ hpl₀
    obtain ⟨t, ht, d, hd, hdpos⟩ := probe_schedule_station S n m ds (i + 1) pl hpl
    rw [rowParity_succ] at ht hd
    have ht' : t ∈ ((probeDriver (rowParity i).flip).offset (pos 0 17 0)).stations
        pInitial (prun pInitial (true :: probeTail ds i)).1 := by
      set_option backward.isDefEq.respectTransparency false in
        rw [offset_stations, prun_row_word ds hds i]
      exact ht
    have heq := hcpos.symm.trans (hpos₀.trans (hq.trans hdpos))
    rw [row_cell_succ] at heq
    have hd' : upCell d ∈ upCells (pgeoOf (rowParity i).flip t.1 t.2.1) :=
      List.mem_map.mpr ⟨d, hd, rfl⟩
    have hsep := sep_row_next ⟨pgeoOf (rowParity i) t₀.1 t₀.2.1,
        pgeoOf_lt (rowParity i) t₀.1 t₀.2.1⟩
      ⟨pgeoOf (rowParity i).flip t.1 t.2.1, pgeoOf_lt (rowParity i).flip t.1 t.2.1⟩
    refine sepX_sound hsep hc hd' ?_ (Position.translate_injective (rowOffset n m ds i) heq)
    show chainOK (pgeoOf (rowParity i) t₀.1 t₀.2.1)
      (pgeoOf (rowParity i).flip t.1 t.2.1) _ = true
    by_cases hl : t₀.2.2.length = t.2.2.length
    · have hbit := stations_align (rowParity i) (rowParity i).flip (pos 0 17 0)
        (probeTail ds i) pInitial pInitial true t₀ ht₀ t ht' hl
      obtain ⟨hp₀, _⟩ := pgeoOf_parts (rowParity i) t₀.1 t₀.2.1
      obtain ⟨hp₁, hb₁⟩ := pgeoOf_parts (rowParity i).flip t.1 t.2.1
      unfold chainOK
      set_option backward.isDefEq.respectTransparency false in
        rw [hl, sub_self, hp₀, hp₁, hb₁, gOut_pgeoOf, hbit]
      cases hpar : rowParity i <;> cases (pdelta t₀.1 t₀.2.1).1 <;> decide
    · unfold chainOK
      rw [Bool.or_eq_true]
      apply Or.inl
      apply bne_iff_ne.mpr
      omega
  · obtain ⟨j, _, g, c, hc, hp⟩ := probe_effect_cell S n m ds i q hp
    rw [row_final_position, row_cell_succ] at hq
    change q = Position.translate (rowOffset n m ds i) (cp 0 finalCell) at hq
    exact sepX_sound (sep_row_final g) hc (List.mem_singleton_self _) rfl
      (Position.translate_injective (rowOffset n m ds i) (hp.symm.trans hq))

/-- Every earlier probe write misses every later probe vacancy, with the
word relation derived from the nonempty value field. -/
theorem probe_later_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hds : ds ≠ []) (i j : ℕ) (hij : i < j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  by_cases hs : j = i + 1
  · subst j
    exact probe_next_probe_disjoint S n m ds hds i
  · exact probe_probe_distant S n m ds i j (by omega)

/-- Every earlier reset write misses every later probe vacancy. -/
theorem reset_later_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i < j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  by_cases hs : j = i + 1
  · subst j
    exact reset_next_probe_disjoint S n m ds i
  · exact reset_probe_distant S n m ds i j (by omega)

/-- A probe write misses the required vacancies of every strictly later
reset, combining the successor certificate with the y-bound argument. -/
theorem probe_later_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i < j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  by_cases hs : j = i + 1
  · subst j
    exact probe_next_reset_disjoint S n m ds i
  · exact probe_reset_distant S n m ds i j (by omega)

/-- A reset write misses the required vacancies of every strictly later
reset; only the concrete row indices and schedules occur in the statement. -/
theorem reset_later_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i < j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  by_cases hs : j = i + 1
  · subst j
    exact reset_next_reset_disjoint S n m ds i
  · exact reset_reset_distant S n m ds i j (by omega)

/-- Every probe effect misses every reset vacancy scheduled after it,
including the reset of the same generation. -/
theorem probe_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i ≤ j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  by_cases hs : j = i
  · subst j
    exact probe_same_reset_disjoint S n m ds i
  · exact probe_later_reset_disjoint S n m ds i j (by omega)

#print axioms probe_probe_distant
#print axioms probe_reset_distant
#print axioms reset_probe_distant
#print axioms reset_reset_distant
#print axioms probe_next_reset_disjoint
#print axioms reset_next_reset_disjoint
#print axioms probe_next_probe_disjoint
#print axioms reset_next_probe_disjoint
#print axioms probe_later_probe_disjoint
#print axioms reset_later_probe_disjoint
#print axioms probe_later_reset_disjoint
#print axioms reset_later_reset_disjoint
#print axioms probe_same_reset_disjoint
#print axioms probe_reset_disjoint

end Tile.Section4.Round3.ProbeRowHistorySeparation
