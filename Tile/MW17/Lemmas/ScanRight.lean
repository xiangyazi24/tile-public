/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_shape
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# The one-state right-scanning acceptor: execution facts

`scanCfg x k` is the TM0 configuration of `scanRightMachine` after `k ≤ |x|` transitions on input `x`; the machine then
writes one blank into the accepting state at step `|x| + 1` and halts.
-/

namespace MW17.BoundedTM

open Turing

/-- Configuration after `k` right moves: head at `k`, tape `mk' (reverse (take k x)) (drop k x)`. -/
def scanCfg (x : Input) (k : ℕ) : LocatedCfg ScanState :=
  ⟨⟨ScanState.scan, Tape.mk' (ListBlank.mk ((encodeInput x).take k).reverse)
      (ListBlank.mk ((encodeInput x).drop k))⟩, (k : ℤ)⟩

theorem encodeInput_length (x : Input) : (encodeInput x).length = x.length := by
  simp [encodeInput]

theorem encodeInput_ne_blank (x : Input) (k : ℕ) (hk : k < (encodeInput x).length) :
    (encodeInput x)[k] ≠ Symbol.blank := by
  have hx : k < x.length := by rwa [encodeInput_length] at hk
  simp only [encodeInput, List.getElem_map]
  split <;> simp

theorem scan_step_lt (x : Input) {k : ℕ} (hk : k < x.length) :
    scanRightMachine.step (scanCfg x k) = some (scanCfg x (k + 1)) := by
  have hk' : k < (encodeInput x).length := by rwa [encodeInput_length]
  have hd : (encodeInput x).drop k = (encodeInput x)[k] :: (encodeInput x).drop (k + 1) :=
    List.drop_eq_getElem_cons hk'
  have hne := encodeInput_ne_blank x k hk'
  have htake : (encodeInput x).take (k + 1) = (encodeInput x).take k ++ [(encodeInput x)[k]] :=
    List.take_succ_eq_append_getElem hk'
  have htr : scanTransition ScanState.scan (encodeInput x)[k] =
      some (ScanState.scan, TM0.Stmt.move Dir.right) := by
    generalize (encodeInput x)[k] = s at hne ⊢
    cases s <;> simp_all [scanTransition]
  simp only [Machine.step, scanCfg, scanRightMachine, Tape.mk'_head, hd, ListBlank.head_mk,
    List.headI_cons, htr, Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk,
    htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp

theorem scan_run_le (x : Input) : ∀ k, k ≤ x.length →
    scanRightMachine.runFor x k = scanCfg x k
  | 0, _ => by
      simp [Machine.runFor, initial, scanCfg, TM0.init, Tape.mk₁, Tape.mk₂]
      rfl
  | k + 1, hk => by
      have h := scan_run_le x k (by omega)
      simp [Machine.runFor, h, scan_step_lt x (show k < x.length by omega)]

theorem scan_step_end (x : Input) :
    scanRightMachine.step (scanCfg x x.length) =
      some ⟨⟨ScanState.accept, Tape.write Symbol.blank
        (Tape.mk' (ListBlank.mk ((encodeInput x).take x.length).reverse)
          (ListBlank.mk ((encodeInput x).drop x.length)))⟩, (x.length : ℤ)⟩ := by
  have hd : (encodeInput x).drop x.length = [] := by
    apply List.drop_of_length_le
    rw [encodeInput_length]
  have hblank : (default : Symbol) = Symbol.blank := rfl
  simp [Machine.step, scanCfg, scanRightMachine, hd, ListBlank.head_mk, scanTransition, hblank]

theorem scan_run_succ (x : Input) :
    (scanRightMachine.runFor x (x.length + 1)).core.q = ScanState.accept ∧
    (scanRightMachine.runFor x (x.length + 1)).head = (x.length : ℤ) := by
  have h := scan_run_le x x.length le_rfl
  simp [Machine.runFor, h, scan_step_end]

theorem scan_not_halted (x : Input) {k : ℕ} (hk : k ≤ x.length) :
    ¬ scanRightMachine.HaltedBy x k := by
  unfold Machine.HaltedBy
  rw [scan_run_le x k hk]
  rcases Nat.lt_or_ge k x.length with h | h
  · rw [scan_step_lt x h]; simp
  · have : k = x.length := le_antisymm hk h
    subst this
    rw [scan_step_end]; simp

theorem scan_halted (x : Input) : scanRightMachine.HaltedBy x (x.length + 1) := by
  unfold Machine.HaltedBy
  obtain ⟨hq, -⟩ := scan_run_succ x
  generalize scanRightMachine.runFor x (x.length + 1) = c at hq ⊢
  obtain ⟨⟨q, tape⟩, h⟩ := c
  simp only at hq
  subst hq
  simp [Machine.step, scanRightMachine, scanTransition]

theorem scan_spec (x : Input) :
    scanRightMachine.FirstHaltsAt x (x.length + 1) ∧
    scanRightMachine.Accepts x ∧
    scanRightMachine.UsesSpaceThrough x (x.length + 1) (x.length + 1) := by
  have hrun := scan_run_succ x
  refine ⟨⟨scan_halted x, fun j hj => scan_not_halted x (by omega)⟩,
    ⟨x.length + 1, scan_halted x, ?_⟩, ?_⟩
  · rw [hrun.1]
    simp [scanRightMachine]
  · refine ⟨0, (x.length : ℤ), by omega, by omega, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j (x.length + 1) with h | h
      · rw [scan_run_le x j (by omega)]
        simp only [scanCfg]
        omega
      · have : j = x.length + 1 := by omega
        subst this
        rw [hrun.2]
        omega
    · intro i hi
      omega

theorem scan_bounds :
    scanRightMachine.HaltsWithinTimeSpace (fun n => n + 1) (fun n => n + 1) := by
  intro x
  obtain ⟨hfirst, -, hspace⟩ := scan_spec x
  exact ⟨x.length + 1, le_rfl, hfirst.1, hspace⟩

theorem scan_unbounded : scanRightMachine.AcceptingTimeUnbounded (fun n => n + 1) := by
  intro K
  refine ⟨List.replicate K true, (scan_spec _).2.1, ?_⟩
  simp

end MW17.BoundedTM
