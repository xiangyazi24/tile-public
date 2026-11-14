/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverDelay
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Section4.U4.DelayStructuralSegmentReceivers
public import Tile.Section4.U4.DelayStructuralStageGeometry
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Tile.Section4.Round3.PassDriverDelayRoute
public import Tile.Section4.U4.DelayStructuralStagePrefixContacts
public import Tile.Section4.U4.DelayStructuralStagePrefixNear

@[expose] public section


/-!
# The DELAY stage: `P(L)` forced passes ending at the `LAUNCH_R` gate

R4 §6.12: a DELAY stage on a word `w` of length `L ≥ 2` with header `1` runs
`P(L) = p_{L-1} + 1` R1 passes, generation `g` at `y = 17 g`, each pass over a
row of `L` stations (`PassDriverDelay`) followed by the return route of the
key it exposes (`PassDriverDelayRoute`); the last pass exposes the final key,
whose route ends at the rotated `LAUNCH_R` gate.  This module sets up the
geometry of the whole stage:

* frames: pass `g` is `delayDriver μ (par g)` at offset `(0, 17 g, 0)`; its
  station with `k` symbols still to read sits at `x`-index `k` (offset
  `-32 k`); the prefix and the gate route sit at `x`-index `0`, segment `i` at
  `x`-index `i`, the head at `x`-index `L - 1`;
* cell predicates of every piece of every round (`StCell`, `PreCell`,
  `SegCell`, `HeadCell`, `ZCell`);
* `inst_apart` / `inst_far`: two placed patterns are disjoint when their
  relative offset satisfies the source-family exclusion, or at least two
  pitches separate them along `x` or along the generations.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverDelayStage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralStageGeometry
open Tile.Section4.U4.DelayStructuralStagePrefixNear
open Tile.Section4.U4.DelayStructuralStagePrefixContacts
open Tile.Section4.U4.DelayStructuralStagePrefixBoundary
open Tile.Section4.U4.DelayStructuralStageBoxes
open Tile.Section4.U4.DelayStructuralStageNear
open Tile.Section4.U4.DelayStructuralSegmentGeometry
open Tile.Section4.Round3.PassDriverDelay Tile.Section4.Round3.PassDriverDelayRoute
open Tile.Section4.U4.DelayStructuralWord (run passStart stageRow passKey isOutPhase)

/-! ## Offsets -/

/-- The planar offset `(a, b, 0)`. -/
abbrev ofs (a b : ℤ) : Position 3 := pos a b 0

theorem pos_apply0 (a b c : ℤ) : pos a b c 0 = a := rfl
theorem pos_apply1 (a b c : ℤ) : pos a b c 1 = b := rfl
theorem pos_apply2 (a b c : ℤ) : pos a b c 2 = c := rfl

theorem translate_ofs_ofs (a b c d : ℤ) (q : Position 3) :
    Position.translate (ofs a b) (Position.translate (ofs c d) q) =
      Position.translate (ofs (a + c) (b + d)) q := by
  funext i
  fin_cases i <;> simp [Position.translate_apply, pos] <;> ring

theorem translate_ofs_apply (a b : ℤ) (q : Position 3) :
    Position.translate (ofs a b) q 0 = q 0 + a ∧ Position.translate (ofs a b) q 1 = q 1 + b ∧
      Position.translate (ofs a b) q 2 = q 2 := by
  simp [Position.translate_apply, pos]
  constructor <;> ring

theorem delay_origin (μ : Mode) (p : Parity) (k : ℕ) :
    (delayDriver μ p).origin k = ofs (-32 * k) 0 := by
  funext i
  rw [Driver.origin_apply]
  fin_cases i <;> simp [delayDriver, Tile.Section4.U4.DelayStructuralPassDriver.driver, pos] <;> ring

theorem route_origin (μ : Mode) (p : Parity) (key : DState) (k : ℕ) :
    (routeDriver μ p key).origin k = ofs (32 * k) 0 := by
  funext i
  rw [Driver.origin_apply]
  fin_cases i <;> simp [routeDriver, Tile.Section4.U4.DelayStructuralRouteDriver.routeDriver, pos] <;> ring

/-! ## Parities and rows -/

/-- The parity of generation `g` when generation `0` has parity `p0`. -/
def par (p0 : Parity) (g : ℕ) : Parity := if g % 2 = 0 then p0 else p0.flip

theorem flip_flip (p : Parity) : p.flip.flip = p := by cases p <;> rfl

theorem par_succ (p0 : Parity) (g : ℕ) : par p0 (g + 1) = (par p0 g).flip := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one g with h | h
  · have h1 : ¬ (g + 1) % 2 = 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (g + 1) % 2 = 0 := by omega
    have h2 : ¬ g % 2 = 0 := by omega
    rw [if_pos h1, if_neg h2, flip_flip]

theorem run_length : ∀ (s : DState) (u : List Bool), (run s u).1.length = u.length
  | _, [] => rfl
  | s, b :: u => by simp [run, run_length _ u]

theorem stageRow_length (w : List Bool) : ∀ g, (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

/-- The bit of row `g` read at `x`-index `k` (the station with `k` symbols after it). -/
def rowBit (w : List Bool) (g k : ℕ) : Bool := ((stageRow w g)[w.length - 1 - k]?).getD false

/-! ## Stations and runs -/

theorem offset_stations {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)
    (v : Position d) : ∀ (s : D.State) (u : List Bool),
    (D.offset v).stations s u = D.stations s u
  | _, [] => rfl
  | s, b :: u => by
      simp only [Driver.stations_cons]
      exact congrArg _ (offset_stations D v _ u)

set_option backward.isDefEq.respectTransparency false in
/-- A station of a DELAY pass reads the row at its own index and writes the
next row there. -/
theorem stations_run (μ : Mode) (p : Parity) :
    ∀ (s : DState) (u : List Bool), ∀ t ∈ (delayDriver μ p).stations s u,
      u[u.length - 1 - t.2.2.length]? = some t.2.1 ∧
      (run s u).1[u.length - 1 - t.2.2.length]? = some (delta t.1 t.2.1).1
  | _, [], t, ht => by simp at ht
  | s, b :: u, t, ht => by
      rw [Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp [run]
      · have hlt := (delayDriver μ p).stations_length_lt _ _ t ht
        obtain ⟨h1, h2⟩ := stations_run μ p _ u t ht
        have hidx : (b :: u).length - 1 - t.2.2.length = (u.length - 1 - t.2.2.length) + 1 := by
          simp only [List.length_cons]; omega
        rw [hidx]
        refine ⟨by simpa using h1, ?_⟩
        simp only [run, List.getElem?_cons_succ]
        exact h2

/-- Every index of a row has its station. -/
theorem stations_cover {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label) :
    ∀ (s : D.State) (u : List Bool) (k : ℕ), k < u.length →
      ∃ t ∈ D.stations s u, t.2.2.length = k
  | _, [], k, hk => by simp at hk
  | s, b :: u, k, hk => by
      by_cases hku : k = u.length
      · exact ⟨(s, b, u), by simp, hku.symm⟩
      · obtain ⟨t, ht, htk⟩ := stations_cover D (D.step s b) u k (by simp at hk; omega)
        exact ⟨t, by simp [ht], htk⟩

/-! ## Placed patterns -/

/-- The cells of a pattern placed at `x`-index `k` in generation `g`. -/
theorem translate_eq_iff (a b c d : ℤ) (q q' : Position 3) :
    Position.translate (ofs a b) q = Position.translate (ofs c d) q' ↔
      Position.translate (ofs (a - c) (b - d)) q = q' := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    fin_cases i <;> simp [Position.translate_apply, pos] at this ⊢ <;> linarith
  · intro h
    subst h
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> ring

/-- A source-relative separation certificate gives separation after placement. -/
theorem inst_apart {CA CB : List (Position 3)} (kA gA kB gB : ℕ)
    (h : NearApart CA CB ((kB : ℤ) - kA) ((gA : ℤ) - gB)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  apply h qA hqA qB hqB
  rw [translate_eq_iff] at heq
  convert heq using 1 <;> congr 1 <;> funext i
  all_goals fin_cases i <;> simp [pos] <;> ring

/-- Reverse a relative source separation. -/
theorem near_symm {A B : List (Position 3)} {m n : Int}
    (h : NearApart A B m n) : NearApart B A (-m) (-n) := by
  intro r hr q hq heq
  apply h q hq r hr
  rw [← heq]
  funext i
  fin_cases i <;> simp [Position.translate_apply,pos] <;> ring

/-- Source rectangle used for far-offset separation. -/
abbrev Bounded := Tile.Section4.U4.DelayStructuralStageGeometry.Bounded

theorem Bounded.mono {ylo ylo' : ℤ} {C : List (Position 3)} (h : Bounded ylo C)
    (hle : ylo' ≤ ylo) : Bounded ylo' C := by
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := h q hq
  exact ⟨h1, h2, le_trans hle h3, h4⟩

/-- **Far patterns are disjoint**: two or more pitches apart along `x`, or two
or more generations apart when the upper pattern starts at `y ≥ -1`. -/
theorem inst_far {CA CB : List (Position 3)} {yA yB : ℤ}
    (hA : Bounded yA CA) (hB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hfar : kA + 2 ≤ kB ∨ kB + 2 ≤ kA ∨ (gA + 2 ≤ gB ∧ -1 ≤ yB) ∨ (gB + 2 ≤ gA ∧ -1 ≤ yA)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  obtain ⟨ax1, ax2, ay1, ay2⟩ := hA qA hqA
  obtain ⟨bx1, bx2, by1, by2⟩ := hB qB hqB
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  simp [Position.translate_apply, pos] at hx hy
  rcases hfar with h | h | ⟨h, hy'⟩ | ⟨h, hy'⟩
  · have : ((kA : ℤ) + 2 ≤ kB) := by exact_mod_cast h
    linarith
  · have : ((kB : ℤ) + 2 ≤ kA) := by exact_mod_cast h
    linarith
  · have : ((gA : ℤ) + 2 ≤ gB) := by exact_mod_cast h
    linarith
  · have : ((gB : ℤ) + 2 ≤ gA) := by exact_mod_cast h
    linarith

/-- Near offsets use source-family exclusions; far offsets use rectangles. -/
theorem pattern_apart {CA CB : List (Position 3)} {yA yB : ℤ}
    (bA : Bounded yA CA) (bB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hyA : gB + 2 ≤ gA → -1 ≤ yA) (hyB : gA + 2 ≤ gB → -1 ≤ yB)
    (hnearSource : ∀ m n : ℤ, -1 ≤ m → m ≤ 1 → -1 ≤ n → n ≤ 1 → m = (kB : ℤ) - kA →
      n = (gA : ℤ) - gB → NearApart CA CB m n) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  by_cases hnear : kB ≤ kA + 1 ∧ kA ≤ kB + 1 ∧ gB ≤ gA + 1 ∧ gA ≤ gB + 1
  · exact inst_apart kA gA kB gB
      (hnearSource _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl)
  · apply inst_far bA bB kA gA kB gB
    by_cases h1 : kA + 2 ≤ kB
    · exact Or.inl h1
    by_cases h2 : kB + 2 ≤ kA
    · exact Or.inr (Or.inl h2)
    by_cases h3 : gA + 2 ≤ gB
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hyB h3⟩))
    have h4 : gB + 2 ≤ gA := by omega
    exact Or.inr (Or.inr (Or.inr ⟨h4, hyA h4⟩))

/-! ## The keys of the stage -/

section Keys

open Tile.Section4.U4.DelayStructuralWord in
/-- The last pass of the stage: `p_{L-1}`. -/
def lastPass (w : List Bool) : ℕ := DelayTransducer.phasePass (w.length - 1)

variable {w : List Bool}

open Tile.Section4.U4.DelayStructuralWord DelayTransducer in
/-- **The key of pass `g`** (`g ≤ p_{L-1}`): idle at an idle phase, or the
deposit of output `m` at `g = p_m`. -/
theorem passKey_cases (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) :
    (isOutPhase (g % 32) = false ∧ passKey w g = .idle (g % 32)) ∨
    (∃ m < w.length, g = phasePass m ∧ isOutPhase (g % 32) = true ∧
      passKey w g = .deposit (g % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  by_cases hout : phasePass (outsBefore g) = g
  · right
    have hm := outsBefore_le_last w g hg
    refine ⟨outsBefore g, by omega, hout.symm, (output_iff g).1 hout, ?_⟩
    have := hdep (outsBefore g) (by omega)
    rw [hout] at this
    exact this
  · left
    refine ⟨?_, hidle g hg hout⟩
    cases h : isOutPhase (g % 32)
    · rfl
    · exact absurd ((output_iff g).2 h) hout

theorem passKey_live (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) : (passKey w g).live = true := by
  rcases passKey_cases hw hL g hg with ⟨hph,hk⟩ | ⟨m,hm,hgm,hph,hk⟩ <;>
    simp [hk,DKey.live]

theorem passKey_phase (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) : (passKey w g).phase = g % 32 := by
  rcases passKey_cases hw hL g hg with ⟨-, hk⟩ | ⟨m, -, -, -, hk⟩ <;> rw [hk] <;> rfl

theorem passKey_first (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) (h : (passKey w g).first = true) : g = 0 := by
  rcases passKey_cases hw hL g hg with ⟨-, hk⟩ | ⟨m, -, hgm, -, hk⟩
  · rw [hk] at h; simp [DKey.first] at h
  · rw [hk] at h
    simp only [DKey.first, decide_eq_true_eq] at h
    subst h
    simp [hgm, DelayTransducer.phasePass]

theorem passKey_final_iff (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) : (passKey w g).final = true ↔ g = lastPass w := by
  rcases passKey_cases hw hL g hg with ⟨hph, hk⟩ | ⟨m, hm, hgm, -, hk⟩
  · rw [hk]
    simp only [DKey.final, Bool.false_eq_true, false_iff]
    intro hG
    have h1 : isOutPhase (g % 32) = true := by
      rw [← Tile.Section4.U4.DelayStructuralWord.output_iff, hG, lastPass, Tile.Section4.U4.DelayStructuralWord.outsBefore_phasePass]
    rw [hph] at h1
    simp at h1
  · rw [hk]
    simp only [DKey.final, decide_eq_true_eq, lastPass]
    constructor
    · intro h; rw [hgm, h]
    · intro h
      rw [hgm] at h
      have := congrArg Tile.Section4.U4.DelayStructuralWord.outsBefore h
      rwa [Tile.Section4.U4.DelayStructuralWord.outsBefore_phasePass, Tile.Section4.U4.DelayStructuralWord.outsBefore_phasePass] at this

end Keys

/-! ## The cells of a stage -/

section Cells

variable (p0 : Parity) (w : List Bool)

/-- Station cells of generation `g`: the template of the station at `x`-index
`k` reads `rowBit g k` and writes `rowBit (g + 1) k`. -/
def StCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ k < w.length, ∃ q ∈ geom (par p0 g) (rowBit w g k) (rowBit w (g + 1) k),
    c = Position.translate (ofs (-32 * k) (17 * g)) q

/-- Prefix cells of generation `g`. -/
def PreCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ q ∈ prefixGeom (passKey w g), c = Position.translate (ofs (-32 * (0 : ℕ)) (17 * g)) q

/-- Segment cells of generation `g` (segment `i` at `x`-index `i`). -/
def SegCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ i < w.length, ∃ q ∈ (if i = 0 then segGeomF else segGeomM),
    c = Position.translate (ofs (-32 * i) (17 * g)) q

/-- Head cells of generation `g` (at `x`-index `L - 1`). -/
def HeadCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ q ∈ headGeom, c = Position.translate (ofs (-32 * (w.length - 1 : ℕ)) (17 * g)) q

/-- Gate-route cells of generation `g`. -/
def ZCell (g : ℕ) (c : Position 3) : Prop :=
  ∃ q ∈ zGeom (passKey w g), c = Position.translate (ofs (-32 * (0 : ℕ)) (17 * g)) q

/-- Route cells of generation `g`: prefix, segments and head before the last
pass, the gate route at the last pass. -/
def RouteCell (g : ℕ) (c : Position 3) : Prop :=
  (g < lastPass w ∧ (PreCell w g c ∨ SegCell w g c ∨ HeadCell w g c)) ∨
    (g = lastPass w ∧ ZCell w g c)

/-- All cells of generation `g`. -/
def RoundCell (g : ℕ) (c : Position 3) : Prop := StCell p0 w g c ∨ RouteCell w g c

end Cells

/-! ## Disjointness from source paths -/

abbrev passState (w : List Bool) (g : Nat) : DState :=
  (run (passStart g) (stageRow w g)).2

private theorem pre_bound (w : List Bool) (g : Nat) :
    Bounded (if (passKey w g).first then -15 else -1) (prefixGeom (passKey w g)) :=
  prefix_bound (passState w g)

private theorem z_bound (w : List Bool) (g : Nat) :
    Bounded (-1) (zGeom (passKey w g)) := gate_bound (passState w g)

theorem st_bound (p : Parity) (b bp : Bool) : Bounded (-1) (geom p b bp) :=
  station_bound p b bp

theorem route_bound : Bounded (-1) segGeomF ∧ Bounded (-1) segGeomM ∧ Bounded (-1) headGeom :=
  ⟨segment_bound true,segment_bound false,head_bound⟩

private theorem segment_geom_at (i : Nat) :
    (if i = 0 then segGeomF else segGeomM) = segmentPositions (decide (i = 0)) := by
  by_cases h : i = 0 <;> simp [h]

section Apart
variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}
variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

theorem pre_ylo (hg : g ≤ lastPass w) (h : 1 ≤ g) :
    (-1 : ℤ) ≤ (if (passKey w g).first then -15 else -1) := by
  cases hf : (passKey w g).first
  · simp
  · exact absurd (passKey_first hw hL g hg hf) (by omega)

private theorem passKey_nonfirst (hg : g ≤ lastPass w) (h : 1 ≤ g) :
    (passKey w g).first = false := by
  cases hf : (passKey w g).first
  · rfl
  · exact absurd (passKey_first hw hL g hg hf) (by omega)

omit hw hL in
theorem apart_st_st (hlt : g < g') (hA : StCell p0 w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  by_cases hm0 : m = 0
  · rw [hm0]
    have hk : kB = kA := by omega
    have hg : g' = g + 1 := by omega
    subst kB; subst g'
    rw [par_succ]
    exact station_next_generation_apart _ _ _ _
  · exact station_cross_generation_apart _ _ _ _ _ _ m (by omega)

theorem apart_st_pre (hg' : g' < lastPass w) (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) (pre_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_station_apart _ (prefix_boundary (passKey w g'))
    (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)
    (-m) (-n) (by omega) (by omega))

omit hw hL in
theorem apart_st_seg (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) (segment_bound (decide (kB = 0)))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 ∨ n = 0 := by omega
  rcases hn0 with rfl | rfl
  · exact station_next_segment_apart _ _ _ _ _
  · exact station_same_segment_apart _ _ _ _ m (by omega)

omit hw hL in
theorem apart_st_hd (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) head_bound
    kA g (w.length-1) g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 ∨ n = 0 := by omega
  rcases hn0 with rfl | rfl
  · exact station_next_head_apart _ _ _ _
  · exact station_same_head_apart _ _ _ m (by omega)

theorem apart_st_z (hg' : g' ≤ lastPass w) (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) (z_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_station_apart _ (gate_boundary (passKey w g'))
    (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)
    (-m) (-n) (by omega) (by omega))

theorem apart_pre_st (hg : g < lastPass w) (hlt : g < g') (hA : PreCell w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    0 g kB g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  exact boundary_station_apart _ (prefix_boundary (passKey w g)) _ _ _ m n
    (by omega) (by omega)

theorem apart_pre_pre (hg' : g' < lastPass w) (hlt : g < g') (hA : PreCell w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) (pre_bound w g')
    0 g 0 g' (fun h => by omega) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hm0 : m = 0 := by omega
  have hn0 : n = -1 := by omega
  have hgstep : g' = g + 1 := by omega
  rw [hm0,hn0]
  have hf : (passKey w g').first = false := passKey_nonfirst hw hL hg'.le (by omega)
  have hp : (passKey w g').phase = ((passKey w g).phase + 1) % 32 := by
    rw [passKey_phase hw hL g' hg'.le, passKey_phase hw hL g (by omega)]
    omega
  have h := consecutive_prefix_apart (passState w g) (passState w g') hf hp
  intro q hq r hr heq
  exact h q hq r (List.mem_append_left _ hr) heq

theorem apart_pre_seg (hg : g < lastPass w) (hle : g ≤ g') (hA : PreCell w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart (pre_bound w g) (segment_bound (decide (kB = 0)))
    0 g kB g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  exact boundary_segment_apart _ (prefix_boundary (passKey w g)) _ m n
    (by omega) (by omega) (by intro hm0 hn1; omega)

theorem apart_pre_hd (hg : g < lastPass w) (hle : g ≤ g') (hA : PreCell w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) head_bound
    0 g (w.length-1) g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  exact boundary_head_apart _ (prefix_boundary (passKey w g)) m n (by omega)

theorem apart_pre_z (hg : g < lastPass w) (hg' : g' = lastPass w) (hle : g ≤ g') (hA : PreCell w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) (z_bound w g')
    0 g 0 g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hm0 : m = 0 := by omega
  have hn0 : n = -1 := by omega
  have hgstep : g' = g + 1 := by omega
  rw [hm0,hn0]
  have hf : (passKey w g').first = false := passKey_nonfirst hw hL hg'.le (by omega)
  have hp : (passKey w g').phase = ((passKey w g).phase + 1) % 32 := by
    rw [passKey_phase hw hL g' hg'.le, passKey_phase hw hL g (by omega)]
    omega
  have h := consecutive_prefix_apart (passState w g) (passState w g') hf hp
  intro q hq r hr heq
  exact h q hq r (List.mem_append_right _ hr) heq

omit hw hL in
theorem apart_seg_st (hlt : g < g') (hA : SegCell w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0))) (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact segment_next_station_apart (par p0 g') (rowBit w g' kB)
    (rowBit w (g'+1) kB) (decide (kA = 0)) m (by omega) (by
    intro hi
    have hi0 : kA = 0 := by simpa only [decide_eq_true_eq] using hi
    omega)

theorem apart_seg_pre (hg' : g' < lastPass w) (hlt : g < g') (hA : SegCell w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0))) (pre_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_segment_apart _ (prefix_boundary (passKey w g'))
    (decide (kA = 0)) (-m) (-n) (by omega) (by omega) (by
      intro hm0 hn1
      have hi0 : kA = 0 := by omega
      simp [hi0]))

omit hw hL in
theorem apart_seg_seg (hlt : g < g') (hA : SegCell w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart (segment_bound (decide (kA = 0))) (segment_bound (decide (kB = 0)))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact segment_next_segment_apart _ _ _

omit hw hL in
theorem apart_seg_hd (hle : g ≤ g') (hA : SegCell w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0))) head_bound
    kA g (w.length-1) g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 ∨ n = 0 := by omega
  rcases hn0 with rfl | rfl
  · exact segment_next_head_apart _ _
  · exact segment_same_head_apart _ m (by omega)

theorem apart_seg_z (hg' : g' ≤ lastPass w) (hle : g ≤ g') (hA : SegCell w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0))) (z_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_segment_apart _ (gate_boundary (passKey w g'))
    (decide (kA = 0)) (-m) (-n) (by omega) (by omega) (by
      intro hm0 hn1
      have hi0 : kA = 0 := by omega
      simp [hi0]))

omit hw hL in
theorem apart_hd_st (hlt : g < g') (hA : HeadCell w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart head_bound (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    (w.length-1) g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact head_next_station_apart _ _ _ m (by omega)

theorem apart_hd_pre (hg' : g' < lastPass w) (hlt : g < g') (hA : HeadCell w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart head_bound (pre_bound w g')
    (w.length-1) g 0 g' (fun _ => le_rfl) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_head_apart _ (prefix_boundary (passKey w g'))
    (-m) (-n) (by omega))

omit hw hL in
theorem apart_hd_seg (hlt : g < g') (hA : HeadCell w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart head_bound (segment_bound (decide (kB = 0)))
    (w.length-1) g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact head_next_segment_apart _ m (by omega)

omit hw hL in
theorem apart_hd_hd (hlt : g < g') (hA : HeadCell w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart head_bound head_bound
    (w.length-1) g (w.length-1) g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hm0 : m = 0 := by omega
  have hn0 : n = -1 := by omega
  rw [hm0,hn0]
  exact head_next_head_apart

theorem apart_hd_z (hg' : g' ≤ lastPass w) (hle : g ≤ g') (hA : HeadCell w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart head_bound (z_bound w g')
    (w.length-1) g 0 g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_head_apart _ (gate_boundary (passKey w g'))
    (-m) (-n) (by omega))

/-- **Rounds are disjoint**: no cell belongs to two rounds of a stage. -/
theorem round_apart (hlt : g < g') (hg' : g' ≤ lastPass w) (hA : RoundCell p0 w g c)
    (hB : RoundCell p0 w g' c) : False := by
  rcases hA with hA | ⟨hgA, hA | hA | hA⟩ | ⟨hgA, -⟩
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_st_st hlt hA hB
    · exact apart_st_pre hw hL hgB hlt.le hA hB
    · exact apart_st_seg hlt.le hA hB
    · exact apart_st_hd hlt.le hA hB
    · exact apart_st_z hw hL hg' hlt.le hA hB
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_pre_st hw hL hgA hlt hA hB
    · exact apart_pre_pre hw hL hgB hlt hA hB
    · exact apart_pre_seg hw hL hgA hlt.le hA hB
    · exact apart_pre_hd hw hL hgA hlt.le hA hB
    · exact apart_pre_z hw hL hgA hgB hlt.le hA hB
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_seg_st hlt hA hB
    · exact apart_seg_pre hw hL hgB hlt hA hB
    · exact apart_seg_seg hlt hA hB
    · exact apart_seg_hd hlt.le hA hB
    · exact apart_seg_z hw hL hg' hlt.le hA hB
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_hd_st hlt hA hB
    · exact apart_hd_pre hw hL hgB hlt hA hB
    · exact apart_hd_seg hlt hA hB
    · exact apart_hd_hd hlt hA hB
    · exact apart_hd_z hw hL hg' hlt.le hA hB
  · omega

end Apart

#print axioms round_apart
#print axioms passKey_final_iff
#print axioms stations_run
end Tile.Section4.Round3.PassDriverDelayStage
