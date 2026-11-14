/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralControl
public import Tile.Section4.Round3.DelayTransducer

@[expose] public section


/-! The DELAY word program on the semantic source control.  These definitions
replace the generated `DelayWord` program at the Round3 stage consumers. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralWord

open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.Round3.DelayTransducer

/-- Semantic projections of the source state, replacing the generated
87-constructor classifier. -/
def idlePhase (s : DState) : Option Nat :=
  match s.val with
  | .idle phase => some phase.val
  | .output .. => none

def outInfo (s : DState) : Option (Nat × Bool × Bool × Bool) :=
  match s.val with
  | .idle .. => none
  | .output phase first held seen => some (phase.val, first, held, seen)

def isOutPhase (phase : Nat) : Bool :=
  if h : phase < 32 then
    outputPhase ⟨phase, h⟩
  else false

def outState (phase : Nat) (first held seen : Bool) : DState :=
  if h : phase < 32 then
    if ho : outputPhase ⟨phase, h⟩ = true then
      mkOutput ⟨phase, h⟩ ho first held seen
    else initial
  else initial

def run : DState → List Bool → List Bool × DState
  | s, [] => ([], s)
  | s, b :: w =>
      ((delta s b).1 :: (run (delta s b).2 w).1,
       (run (delta s b).2 w).2)

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem delta_idle (phase : Fin 32) (h : outputPhase phase = false)
    (b : Bool) :
    delta (mkIdle phase h) b = (b, mkIdle phase h) := by
  rfl

theorem run_idle (phase : Fin 32) (h : outputPhase phase = false) :
    ∀ w, run (mkIdle phase h) w = (w, mkIdle phase h)
  | [] => rfl
  | b :: w => by
      simp [run, delta_idle phase h b, run_idle phase h w]

theorem delta_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) (b : Bool) : delta s b = (b, s) := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase => rfl
  | output phase first held seen => simp [idlePhase] at h

theorem run_idle_info (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : ∀ w, run s w = (w, s)
  | [] => rfl
  | b :: w => by
      simp [run, delta_idle_info s ph h b, run_idle_info s ph h w]

theorem idle_key (s : DState) (ph : Nat)
    (h : idlePhase s = some ph) : keyOf s = .idle ph := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle phase =>
      simp only [idlePhase, Option.some.injEq] at h
      subst ph
      rfl
  | output phase first held seen => simp [idlePhase] at h

theorem delta_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen read : Bool) :
    delta (mkOutput phase h first held seen) read =
      (held, mkOutput phase h first read (seen || held)) := by
  simp [mkOutput, delta]

def lastOr : Bool → List Bool → Bool
  | held, [] => held
  | _, b :: w => lastOr b w

private theorem any_cons_dropLast (held b : Bool) (w : List Bool) :
    (held :: b :: w).dropLast.any id =
      (held || (b :: w).dropLast.any id) := by
  simp [List.dropLast_cons_cons]

/-- The source output state writes its held bit and retains the last read bit.
This is the word-level fact consumed by the DELAY stage. -/
theorem run_output (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : ∀ w,
    (run (mkOutput phase h first held seen) w).1 = (held :: w).dropLast ∧
    (run (mkOutput phase h first held seen) w).2 =
      mkOutput phase h first (lastOr held w)
        (seen || (held :: w).dropLast.any id)
  | [] => by simp [run, lastOr]
  | b :: w => by
      have ih := run_output phase h first b (seen || held) w
      simp [run, delta_output phase h first held seen b,
        ih.1, ih.2, lastOr, any_cons_dropLast, Bool.or_assoc]

theorem not_all_not (l : List Bool) : (!(l.all fun b => !b)) = l.any id := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

theorem lastOr_fallen (held : Bool) (u : List Bool) (hu : u ≠ []) :
    fallen u = some (lastOr held u) := by
  induction u generalizing held with
  | nil => exact absurd rfl hu
  | cons b u ih =>
      cases u with
      | nil => rfl
      | cons c u =>
          unfold fallen at ih ⊢
          rw [List.getLast?_cons_cons, ih b (by simp)]
          rfl

/-- An output pass started with no held/seen bit is exactly the source
delay-by-one transducer. -/
theorem run_outStart (phase : Fin 32) (h : outputPhase phase = true)
    (first : Bool) (u : List Bool) (hu : u ≠ []) :
    (run (mkOutput phase h first false false) u).1 = shift u ∧
    (run (mkOutput phase h first false false) u).2 =
      mkOutput phase h first (lastOr false u) (!finalTest u) := by
  obtain ⟨hout, hend⟩ := run_output phase h first false false u
  obtain ⟨b, v, rfl⟩ : ∃ b v, u = b :: v := by
    cases u with
    | nil => exact absurd rfl hu
    | cons b v => exact ⟨b, v, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [shift] using hout
  · rw [hend]
    simp [finalTest, not_all_not]

def passStart (g : Nat) : DState :=
  if g = 0 then initial else startOf (g % 32) false

def stageRow (w : List Bool) : Nat → List Bool
  | 0 => w
  | g + 1 => (run (passStart g) (stageRow w g)).1

def passKey (w : List Bool) (g : Nat) : DKey :=
  keyOf (run (passStart g) (stageRow w g)).2

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

/-- The number of outputs strictly before pass `g`: `#{m | ⌈32m/17⌉ < g}`. -/
def outsBefore (g : ℕ) : ℕ := (17 * g + 15) / 32

theorem phase_table :
    ∀ r < 32, (phasePass (outsBefore r) = r ↔ isOutPhase r = true) := by decide

/-- Pass `g` is an output pass exactly when its phase is an output phase. -/
theorem outsBefore_add (g : ℕ) : outsBefore (g + 32) = outsBefore g + 17 := by
  unfold outsBefore; omega

theorem phasePass_add (m : ℕ) : phasePass (m + 17) = phasePass m + 32 := by
  unfold phasePass; omega

/-- The phase schedule is periodic: 32 passes carry 17 outputs. -/
theorem phasePass_outsBefore_shift (r q : ℕ) :
    phasePass (outsBefore (r + 32 * q)) = phasePass (outsBefore r) + 32 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show r + 32 * (q + 1) = (r + 32 * q) + 32 by ring, outsBefore_add, phasePass_add, ih]
      ring

theorem output_iff (g : ℕ) : phasePass (outsBefore g) = g ↔ isOutPhase (g % 32) = true := by
  rw [← phase_table (g % 32) (Nat.mod_lt _ (by omega))]
  have key := phasePass_outsBefore_shift (g % 32) (g / 32)
  rw [Nat.mod_add_div] at key
  rw [key]
  have := Nat.mod_add_div g 32
  constructor <;> intro h <;> omega

theorem outsBefore_ge (g : ℕ) : g ≤ phasePass (outsBefore g) := by
  unfold phasePass outsBefore; omega

theorem outsBefore_succ_out (g : ℕ) (h : phasePass (outsBefore g) = g) :
    outsBefore (g + 1) = outsBefore g + 1 := by
  unfold phasePass outsBefore at *; omega

theorem outsBefore_succ_idle (g : ℕ) (h : phasePass (outsBefore g) ≠ g) :
    outsBefore (g + 1) = outsBefore g := by
  have := outsBefore_ge g
  unfold phasePass outsBefore at *; omega

theorem outsBefore_phasePass (m : ℕ) : outsBefore (phasePass m) = m := by
  unfold phasePass outsBefore; omega


/-- The start-state table as a Boolean check. -/
def startOK (r : ℕ) : Bool :=
  (!isOutPhase r || (decide (startOf r false = outState r false false false) &&
    decide (outInfo (outState r false false false) = some (r, false, false, false)))) &&
  (isOutPhase r || decide (idlePhase (startOf r false) = some r))

theorem startOK_all : ∀ r < 32, 0 < r → startOK r = true := by decide

theorem start_table :
    ∀ r < 32, 0 < r →
      (isOutPhase r = true →
        startOf r false = outState r false false false ∧
        outInfo (outState r false false false) = some (r, false, false, false)) ∧
      (isOutPhase r = false → idlePhase (startOf r false) = some r) := by
  intro r hr hpos
  have h := startOK_all r hr hpos
  unfold startOK at h
  constructor
  · intro ho
    simpa [ho] using h
  · intro ho
    simpa [ho] using h

theorem initial_table :
    initial = outState 0 true false false ∧
    outInfo (outState 0 true false false) = some (0, true, false, false) ∧
    isOutPhase 0 = true := by decide

theorem start_table_zero :
    startOf 0 false = outState 0 false false false ∧
    outInfo (outState 0 false false false) = some (0, false, false, false) := by decide

/-- The start state of an output pass. -/
theorem passStart_out (g : ℕ) (h : isOutPhase (g % 32) = true) :
    passStart g = outState (g % 32) (decide (g = 0)) false false ∧
    outInfo (outState (g % 32) (decide (g = 0)) false false) =
      some (g % 32, decide (g = 0), false, false) := by
  unfold passStart
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl]
    exact ⟨initial_table.1, initial_table.2.1⟩
  · have hgb : decide (g = 0) = false := decide_eq_false hg
    rw [if_neg hg, hgb]
    by_cases hr : g % 32 = 0
    · rw [hr]; exact start_table_zero
    · exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).1 h

/-- The start state of an idle pass. -/
theorem passStart_idle (g : ℕ) (h : isOutPhase (g % 32) = false) :
    idlePhase (passStart g) = some (g % 32) := by
  unfold passStart
  have hr : g % 32 ≠ 0 := by
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have hg : g ≠ 0 := by intro h0; subst h0; exact hr rfl
  rw [if_neg hg]
  exact (start_table (g % 32) (Nat.mod_lt _ (by omega)) (by omega)).2 h

theorem outState_eq (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) :
    outState phase.val first held seen = mkOutput phase h first held seen := by
  simp [outState, phase.isLt, h]

theorem delayRow_ne_nil (w : List Bool) (m : ℕ) (hm : m < w.length) :
    delayRow m w ≠ [] := by
  intro he
  have hlen := congrArg List.length he
  rw [length_delayRow m w (by omega), List.length_nil] at hlen
  omega

/-- Before pass `g`, the semantic control has applied precisely the output
passes preceding `g`. -/
theorem stageRow_eq (w : List Bool) :
    ∀ g, outsBefore g ≤ w.length → stageRow w g = delayRow (outsBefore g) w := by
  intro g
  induction g with
  | zero => intro _; simp [stageRow, outsBefore, delayRow]
  | succ g ih =>
      intro hle
      by_cases hout : phasePass (outsBefore g) = g
      · have hs := outsBefore_succ_out g hout
        have hlt : outsBefore g < w.length := by omega
        have hphase := (output_iff g).1 hout
        obtain ⟨hstart, _⟩ := passStart_out g hphase
        let phase : Fin 32 := ⟨g % 32, Nat.mod_lt _ (by omega)⟩
        have ho : outputPhase phase = true := by
          simpa [isOutPhase, phase.isLt, phase] using hphase
        simp only [stageRow]
        rw [ih (by omega), hstart, outState_eq phase ho,
          (run_outStart phase ho (decide (g = 0)) _ (delayRow_ne_nil w _ hlt)).1,
          hs, shift_delayRow _ _ hlt]
      · have hs := outsBefore_succ_idle g hout
        have hphase : isOutPhase (g % 32) = false := by
          cases hh : isOutPhase (g % 32)
          · rfl
          · exact absurd ((output_iff g).2 hh) hout
        simp only [stageRow]
        rw [ih (by omega), run_idle_info _ _ (passStart_idle g hphase), hs]


theorem outsBefore_le_last (w : List Bool) (g : ℕ) (hg : g ≤ phasePass (w.length - 1)) :
    outsBefore g ≤ w.length - 1 := by
  unfold phasePass outsBefore at *; omega

/-- **The keys of the DELAY stage.**  For a word with header `1` and length
`L ≥ 2`: output `m < L` happens at pass `p_m` and exposes the deposit key of
the bit `w[L-1-m]`, first exactly at `m = 0`, final exactly at `m = L - 1`;
every other pass up to `p_{L-1}` is idle. -/
theorem stage_keys (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ m < w.length, passKey w (phasePass m) =
      .deposit (phasePass m % 32) ((w[w.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = w.length - 1))) ∧
    (∀ g ≤ phasePass (w.length - 1), phasePass (outsBefore g) ≠ g →
      passKey w g = .idle (g % 32)) := by
  constructor
  · intro m hm
    have hob := outsBefore_phasePass m
    have hphase := (output_iff (phasePass m)).1 (by rw [hob])
    obtain ⟨hstart, _⟩ := passStart_out _ hphase
    have hrow := stageRow_eq w (phasePass m) (by rw [hob]; omega)
    rw [hob] at hrow
    have hne := delayRow_ne_nil w m hm
    let phase : Fin 32 := ⟨phasePass m % 32, Nat.mod_lt _ (by omega)⟩
    have ho : outputPhase phase = true := by
      simpa [isOutPhase, phase.isLt, phase] using hphase
    unfold passKey
    rw [hrow, hstart, outState_eq phase ho,
      (run_outStart phase ho (decide (phasePass m = 0)) _ hne).2]
    have hfall := lastOr_fallen false _ hne
    rw [fallen_bit w m hm] at hfall
    have hlast : lastOr false (delayRow m w) = (w[w.length - 1 - m]?).getD false := by
      rw [hfall]; rfl
    have hzero : decide (phasePass m = 0) = decide (m = 0) :=
      decide_eq_decide.mpr (by unfold phasePass; constructor <;> intro h <;> omega)
    rw [hlast, hzero]
    simp only [keyOf]
    by_cases hfin : m = w.length - 1
    · have hft : finalTest (delayRow m w) = true := (final_iff w hw m hm).2 hfin
      have hhead : (w[w.length - 1 - m]?).getD false = true := by
        have : w.length - 1 - m = 0 := by omega
        rw [this, ← List.head?_eq_getElem?, hw]; rfl
      have hm0 : decide (m = 0) = false := decide_eq_false (by omega)
      have hd : decide (m = w.length - 1) = true := decide_eq_true hfin
      simp [mkOutput, phase, hft, hhead, hm0, hd]
    · have hft : finalTest (delayRow m w) = false := by
        cases h : finalTest (delayRow m w)
        · rfl
        · exact absurd ((final_iff w hw m hm).1 h) hfin
      have hd : decide (m = w.length - 1) = false := decide_eq_false hfin
      simp [mkOutput, phase, phasePass, hft, hd]
      intro hm0
      subst m
      decide
  · intro g _ hout
    have hphase : isOutPhase (g % 32) = false := by
      cases h : isOutPhase (g % 32)
      · rfl
      · exact absurd ((output_iff g).2 h) hout
    have hidle := passStart_idle g hphase
    unfold passKey
    rw [run_idle_info _ _ hidle]
    exact idle_key _ _ hidle

/-- The bit deposited by output `m` (read off its key). -/
def depositBit (w : List Bool) (m : ℕ) : Bool :=
  match passKey w (phasePass m) with
  | .deposit _ b _ _ => b
  | _ => false

/-- **DELAY does not change the word.**  Rotated station `i` of the column
receives output `L - 1 - i`; read in station order the column is `w`. -/
theorem column_eq (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (List.range w.length).map (fun i => depositBit w (w.length - 1 - i)) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : w.length - 1 - i < w.length := by omega
    unfold depositBit
    rw [(stage_keys w hw hL).1 _ hlt]
    have : w.length - 1 - (w.length - 1 - i) = i := by omega
    simp [this, List.getElem?_eq_getElem h2]

/-- **The stage stops exactly at pass `p_{L-1}`.**  Every earlier pass exposes
a continuing key (idle, or a non-final deposit); pass `p_{L-1}` exposes the
final deposit of the header bit `1`.  The stage has `delayPasses L` passes. -/
theorem stage_stop (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ g < phasePass (w.length - 1), ∃ ph,
      passKey w g = .idle ph ∨ ∃ b f, passKey w g = .deposit ph b f false) ∧
    passKey w (phasePass (w.length - 1)) =
      .deposit (phasePass (w.length - 1) % 32) true false true := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  constructor
  · intro g hg
    by_cases hout : phasePass (outsBefore g) = g
    · have hm : outsBefore g < w.length - 1 := by
        have := outsBefore_le_last w g hg.le
        rcases Nat.lt_or_eq_of_le this with h | h
        · exact h
        · exfalso; rw [h] at hout; omega
      have hk := hdep (outsBefore g) (by omega)
      rw [hout] at hk
      have hd : decide (outsBefore g = w.length - 1) = false := decide_eq_false (by omega)
      rw [hd] at hk
      exact ⟨g % 32, Or.inr ⟨_, _, hk⟩⟩
    · exact ⟨g % 32, Or.inl (hidle g hg.le hout)⟩
  · have := hdep (w.length - 1) (by omega)
    rw [this]
    have h0 : w.length - 1 - (w.length - 1) = 0 := by omega
    have hm0 : decide (w.length - 1 = 0) = false := decide_eq_false (by omega)
    rw [h0, ← List.head?_eq_getElem?, hw, hm0]
    simp


end Tile.Section4.U4.DelayStructuralWord

#check Tile.Section4.U4.DelayStructuralWord.stage_keys
#check Tile.Section4.U4.DelayStructuralWord.column_eq
#check Tile.Section4.U4.DelayStructuralWord.stage_stop
#print axioms Tile.Section4.U4.DelayStructuralWord.stage_keys
#print axioms Tile.Section4.U4.DelayStructuralWord.column_eq
#print axioms Tile.Section4.U4.DelayStructuralWord.stage_stop
