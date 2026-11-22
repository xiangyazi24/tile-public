/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Chain.Render
import Tile.Construction.Passes.Lift.SemanticWord
import Tile.Construction.Prefix.ReaderChainJoin
import Tile.Construction.Prefix.ReaderTriggerWord
import Tile.Construction.Prefix.WorkingReset
import Tile.Construction.Probe.Lu
import Tile.Construction.Reset.ForwardChain
import Tile.Construction.Intake.Sites
import Tile.Construction.Intake.ApexChain

/-! # Installed intake chronology

The structural PROBE final state is linked to the existing decrement semantics on
actual context digits. The row and reset endpoints retain their installed full tiles
and the context's row offsets.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.ForwardBoundaries

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain
open Tile.Construction.Chain.Render
open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

abbrev BMove := PhysicalMove 3 String

variable {code : CanonicalTargetCode 2}

/-! ## List adapters -/

private theorem snoc_exists {A : Type} :
    ∀ xs : List A, xs ≠ [] → ∃ ys a, xs = ys ++ [a]
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: xs, _ => by
      obtain ⟨ys, z, hz⟩ := snoc_exists (b :: xs) (by simp)
      refine ⟨a :: ys, z, ?_⟩
      simpa only [List.cons_append] using congrArg (List.cons a) hz

private theorem mem_of_head {A : Type} {xs : List A} {a : A}
    (h : xs.head? = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons b bs =>
      have he : b = a := Option.some.inj h
      subst b
      exact List.mem_cons_self

/-- Extract the actual last member and the bond to an appended exit.
The exit is not claimed to be a member of the original list. -/
private theorem last_pair {A : Type} {R : A → A → Prop} (exit : A) :
    ∀ xs : List A, xs ≠ [] → List.IsChain R (xs ++ [exit]) →
      ∃ a, xs.getLast? = some a ∧ a ∈ xs ∧ R a exit
  | [], h, _ => (h rfl).elim
  | [a], _, h => by
      refine ⟨a, rfl, List.mem_cons_self, ?_⟩
      exact (List.isChain_cons_cons.mp h).1
  | a :: b :: xs, _, h => by
      have ht : List.IsChain R ((b :: xs) ++ [exit]) :=
        (List.isChain_cons_cons.mp h).2
      obtain ⟨z, hz, hmem, hstep⟩ :=
        last_pair exit (b :: xs) (by simp) ht
      refine ⟨z, ?_, List.mem_cons_of_mem a hmem, hstep⟩
      change ([a] ++ (b :: xs)).getLast? = some z
      rw [List.getLast?_append, hz] <;> rfl

/-! ## The two installation maps -/

def plainImage (c : ReceiverContext code) (a : BMove) : BMove :=
  (c.place a.1, Tile.Construction.Frames.Frozen.tile c.turn a.2)

def p5Image (c : ReceiverContext code) (a : BMove) : BMove :=
  (c.place a.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)

/-- Only common source labels and rigid geometry are transported. -/
theorem plain_link (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) {a b : BMove} (h : SParent a b) :
    Link hcode hseed (plainImage c a) (plainImage c b) := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨Tile.Construction.Family.OwnedFrame.turnJ c.turn e, ?_, ?_⟩
  · change Position.translate _ (c.place b.1) = c.place a.1
    rw [← place_step, hp]
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨Tile.Construction.Frames.Frozen.label c.turn l, ?_, ?_,
      strength_pos (hcode := hcode) (hseed := hseed) (Tile.Construction.Frames.Frozen.label c.turn
          l)⟩
    · change Tile.Construction.Frames.Frozen.tile c.turn b.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e) = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face, hl] <;> rfl
    · change Tile.Construction.Frames.Frozen.tile c.turn a.2
        (Tile.Construction.Family.OwnedFrame.turnJ c.turn e).opposite = _
      rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, hr] <;> rfl

/-- Asymmetric transport: the Q6 parent is NOT passed through renderS. -/
theorem mixed_link (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) {a b : BMove}
    (h : SParent a b) (hb : Fixed c.side b.2) :
    Link hcode hseed (plainImage c a) (p5Image c b) := by
  change Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2) =
    Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2 at hb
  change Link hcode hseed (plainImage c a)
    (c.place b.1, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (c.side + 2) b.2))
  rw [hb]
  exact plain_link hcode hseed c h

/-! ## CHAIN endpoints and their exact source tiles -/

def chainStart (n : ℕ) : BMove :=
  (headA .P ((n : ℤ) + 2)).move

theorem walk_head (n m : ℕ) :
    (walkMovesT n m).head? = some (chainStart n) := by
  rfl

theorem walk_nonempty (n m : ℕ) : walkMovesT n m ≠ [] := by
  intro h
  have hh := walk_head n m
  rw [h] at hh
  cases hh

theorem chainStart_mem (n m : ℕ) : chainStart n ∈ walkMovesT n m :=
  mem_of_head (walk_head n m)

theorem chainStart_tile (n : ℕ) :
    (chainStart n).2 = Tile.Construction.Prefix.WorkingReset.headTile := rfl

theorem chainStart_pos (n : ℕ) :
    (chainStart n).1 = pos (32 * ((n : ℤ) + 2) - 1) 2 0 := by
  change Tile.Construction.Chain.Chain.cellPos
    (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col ((n : ℤ) + 2))
      (Tile.Construction.Chain.Chain.headE .P).cell) = _
  rw [Tile.Construction.Chain.Chain.headE_P]
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col, Tile.Construction.Chain.Chain.Entry.cell, pos] <;> ring

theorem chain_head (c : ReceiverContext code) :
    c.chainMoves.head? = some (p5Image c (chainStart c.C)) := by
  rw [chainMoves_eq, List.head?_map, walk_head] <;> rfl

theorem walk_fixed (s : Fin 4) (n m : ℕ) (a : BMove)
    (ha : a ∈ walkMovesT n m) : Fixed s a.2 := by
  obtain ⟨r, hr⟩ := walkMovesT_role n m a ha
  unfold Fixed
  rw [hr]
  exact role_fixed (s + 2) r

theorem exit_tile (n m : ℕ) :
    (exitT n m).2 = Tile.Construction.Probe.Lu.sourceLu false .head false := rfl

theorem exit_pos (n m : ℕ) :
    (exitT n m).1 = pos (32 * ((n : ℤ) - m) - 1) 18 (-13) := by
  change Tile.Construction.Chain.Chain.cellPos
    (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col ((n : ℤ) - m))
      (Tile.Construction.Chain.Chain.headE .X).cell) = _
  rw [Tile.Construction.Chain.Chain.headE_X]
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col, Tile.Construction.Chain.Chain.Entry.cell, pos] <;> ring

theorem exit_fixed (s : Fin 4) (n m : ℕ) : Fixed s (exitT n m).2 := by
  unfold Fixed
  rw [exit_tile]
  apply fixed_of_zm
  change Tile.Construction.Probe.Lu.sourceLu false .head false zm ≠ none
  rw [Tile.Construction.Probe.Lu.sourceLu_zm] <;> simp

theorem walk_last_to_exit (n m : ℕ) :
    ∃ a, (walkMovesT n m).getLast? = some a ∧
      a ∈ walkMovesT n m ∧ SParent a (exitT n m) :=
  last_pair (exitT n m) (walkMovesT n m) (walk_nonempty n m)
    (chain_parent_chain n m)

/-! ## Delivered Q6 completion and the final-list adapter -/

theorem original_length (c : ReceiverContext code) :
    c.original.bits.length = c.C + 2 := by
  rw [c.word_eq]
  exact c.fields.full_length

/-- Exact final source state, not only qdone = true. -/
theorem original_done (c : ReceiverContext code) :
    (q6Run .head c.original.bits).2 = .done := by
  have hn : (Tile.Construction.Prefix.ReaderWord.qrun Tile.Construction.Prefix.Q6serGen.qInitial
      c.original.bits).2 =
      Tile.Construction.Prefix.Q6serGen.QState.q_DONE_15_0_p := by
    rw [c.word_eq]
    unfold Tile.Construction.Prefix.ReaderChainJoin.DeliveredInput.word
    rw [Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord_split,
      Tile.Construction.Prefix.ReaderTriggerWord.qrun_append_state,
      Tile.Construction.Prefix.ReaderTriggerWord.qrun_append_state,
      Tile.Construction.Prefix.ReaderTriggerWord.prefix_state _ _ _ _ _ c.fields.fields_length _,
      Tile.Construction.Prefix.ReaderTriggerWord.body_separator_state,
      Tile.Construction.Prefix.ReaderTriggerWord.probeTail_state]
  have h := congrArg Prod.snd
    (q6Run_sourceState Tile.Construction.Prefix.Q6serGen.qInitial c.original.bits)
  change (q6Run .head c.original.bits).2 =
    Tile.Construction.Prefix.Q6serGen.sourceState
      (Tile.Construction.Prefix.ReaderWord.qrun Tile.Construction.Prefix.Q6serGen.qInitial
          c.original.bits).2 at h
  rw [hn] at h
  exact h

/-- Last station of an arbitrary nonempty word; no controller enumeration. -/
private theorem word_snoc_last (S : System 3 String) :
    ∀ (pre : List Bool) (k : ℕ) (s : Tile.Construction.Prefix.State.State) (bit : Bool),
      (Tile.Construction.Passes.Lift.SemanticWord.word S (colOrigin k) s (pre ++ [bit])).getLast? =
        some (Tile.Construction.Passes.Lift.SemanticWord.last S (colOrigin (k + pre.length))
          (q6Run s pre).2 bit)
  | [], k, s, bit => by
      simpa only [List.nil_append, Tile.Construction.Passes.Lift.SemanticWord.word,
        List.append_nil, List.length_nil, Nat.add_zero, q6Run] using
        Tile.Construction.Passes.Lift.SemanticWord.station_last S (colOrigin k) s bit
  | b :: pre, k, s, bit => by
      rw [List.cons_append, Tile.Construction.Passes.Lift.SemanticWord.word,
        ← colOrigin_succ, List.getLast?_append,
        word_snoc_last S pre (k + 1) (Tile.Construction.Prefix.Transition.step s b).2 bit]
      <;> simp only [Option.some_or, List.length_cons, q6Run,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def q6Last (pre : List Bool) (bit : Bool) : BMove :=
  (Position.translate (colOrigin pre.length) (pos 31 1 0),
    Tile.Construction.Prefix.Spelling.physicalSpell
      (Tile.Construction.Prefix.Station.forkTile true (q6Run .head pre).2 bit))

theorem q6_last_of_snoc (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) (pre : List Bool) (bit : Bool)
    (hw : c.original.bits = pre ++ [bit]) :
    ((List.finRange c.original.bits.length).flatMap
      (fun col => c.q6Moves col)).getLast? =
        some (plainImage c (q6Last pre bit)) := by
  rw [q6_flat (hcode := hcode) (hseed := hseed), hw,
    List.getLast?_map,
    word_snoc_last (simulator code hcode hseed) pre 0 .head bit]
  <;> simp only [Nat.zero_add, Option.map_some,
    Tile.Construction.Intake.Chain.frame, Tile.Construction.Passes.Lift.SemanticWord.last,
        plainImage, q6Last]

private theorem q6_chain_source_seam (C : ℕ) (pre : List Bool) (bit : Bool)
    (hlen : pre.length = C + 1)
    (hdone : (Tile.Construction.Prefix.Transition.step (q6Run .head pre).2 bit).2 = .done) :
    SParent (q6Last pre bit) (chainStart C) := by
  refine ⟨ym, ?_, Tile.Construction.Prefix.WorkingReset.resetEntry, ?_, ?_⟩
  · rw [chainStart_pos]
    change Position.translate ym.step (pos (32 * ((C : ℤ) + 2) - 1) 2 0) =
      Position.translate (colOrigin pre.length) (pos 31 1 0)
    rw [hlen]
    funext axis
    fin_cases axis <;>
      simp [colOrigin, Position.translate_apply, Direction.step,
        AxisSign.coefficient, ym, pos] <;> ring
  · rw [chainStart_tile]
    exact Tile.Construction.Prefix.WorkingReset.head_receives
  · change Tile.Construction.Prefix.Spelling.physicalSpell
        (Tile.Construction.Prefix.Station.forkTile true (q6Run .head pre).2 bit) yp =
      some Tile.Construction.Prefix.WorkingReset.resetEntry
    exact (Tile.Construction.Prefix.WorkingReset.completed_fork_head_bond
      (q6Run .head pre).2 bit hdone).trans
        Tile.Construction.Prefix.WorkingReset.head_receives

/-- Requested boundary 1: actual Q6 list to actual CHAIN list. -/
theorem q6_to_chain (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    ∃ a b : BMove,
      ((List.finRange c.original.bits.length).flatMap
        (fun col => c.q6Moves col)).getLast? = some a ∧
      c.chainMoves.head? = some b ∧ Link hcode hseed a b := by
  have hn : c.original.bits ≠ [] := by
    intro he
    have hl := original_length c
    rw [he] at hl
    simp only [List.length_nil] at hl
    omega
  obtain ⟨pre, bit, hw⟩ := snoc_exists c.original.bits hn
  have hlen : pre.length = c.C + 1 := by
    have hl := original_length c
    rw [hw, List.length_append, List.length_singleton] at hl
    omega
  have hd := original_done c
  rw [hw, q6Run_append] at hd
  change (Tile.Construction.Prefix.Transition.step (q6Run .head pre).2 bit).2 = .done at hd
  refine ⟨plainImage c (q6Last pre bit), p5Image c (chainStart c.C),
    q6_last_of_snoc hcode hseed c pre bit hw, chain_head c, ?_⟩
  exact mixed_link hcode hseed c
    (q6_chain_source_seam c.C pre bit hlen hd)
    (walk_fixed c.side c.C c.M (chainStart c.C) (chainStart_mem c.C c.M))

/-! ## The actual first PROBE move is the rendered, unplaced CHAIN exit -/

/-- Only the row-zero head is inspected; no PROBE/reset chain is reproved. -/
theorem probe_zero_head (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    (c.probeMoves hcode hseed (0 : Fin (c.height + 1))).head? =
      some (p5Image c (exitT c.C c.M)) := by
  let S := simulator code hcode hseed
  let D := Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds 0
  let w := Tile.Construction.Probe.RowFrame.probeTail c.fields.ds 0
  let p := Position.translate (D.origin w.length)
    (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds 0)
      (pos (-1) 1 1))
  let pl : S.Placement :=
    ⟨p, Tile.Construction.Prefix.ProbeTailDrivers.luS c.side .even .head⟩
  have hstation : (D.stationSchedule S Tile.Construction.Prefix.ProbeState.State.head
      true w.length).head? = some pl := by
    rfl
  have hw : c.probeWord 0 = true :: w := by
    rfl
  have hraw : (D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (c.probeWord 0)).head? = some pl := by
    have hcons : D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head (true :: w) =
        D.stationSchedule S Tile.Construction.Prefix.ProbeState.State.head true w.length ++
          D.passSchedule S (Tile.Construction.Prefix.ProbeState.step .head true).2 w := rfl
    rw [hw, hcons, List.head?_append, hstation]
    rfl
  have hp : p = (exitT c.C c.M).1 := by
    rw [exit_pos]
    change Position.translate (D.origin w.length)
      (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds 0)
        (pos (-1) 1 1)) =
      pos (32 * ((c.C : ℤ) - c.M) - 1) 18 (-13)
    funext axis
    rw [Position.translate_apply, Position.translate_apply,
      Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases axis <;>
      simp [D, Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS,
          Tile.Construction.Passes.Driver.Driver.offset,
        Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS,
            Tile.Construction.Probe.RowFrame.rowOffset,
        Tile.Construction.Probe.RowFrame.rowParity, w, pos] <;> ring
  have ht : pl.tile = (p5Image c (exitT c.C c.M)).2 := by
    change Tile.Construction.Prefix.ProbeTailDrivers.luS c.side .even .head =
      Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side (exitT c.C c.M).2
    rw [exit_tile]
    change Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (Tile.Construction.FrameZero.Probe.repair
          (Tile.Construction.Probe.Lu.sourceLu false .head false)) =
      Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (Tile.Construction.Probe.Lu.sourceLu false .head false)
    exact congrArg (Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side)
      (Tile.Construction.Probe.Lu.sourceLu_repair false .head false)
  have hm : (c.place pl.position, pl.tile) = p5Image c (exitT c.C c.M) :=
    Prod.ext (congrArg c.place hp) ht
  unfold ReceiverContext.probeMoves
  change ((D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (c.probeWord 0)).map
        (fun x : S.Placement => (c.place x.position, x.tile))).head? = _
  rw [List.head?_map, hraw]
  change some (c.place pl.position, pl.tile) = some (p5Image c (exitT c.C c.M))
  exact congrArg some hm

/-- Requested boundary 2: actual CHAIN last move to actual first PROBE move. -/
theorem chain_to_firstProbe (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    ∃ a b : BMove,
      c.chainMoves.getLast? = some a ∧
      (c.probeMoves hcode hseed (0 : Fin (c.height + 1))).head? = some b ∧
      Link hcode hseed a b := by
  obtain ⟨a, ha, hmem, hstep⟩ := walk_last_to_exit c.C c.M
  refine ⟨p5Image c a, p5Image c (exitT c.C c.M), ?_,
    probe_zero_head hcode hseed c, ?_⟩
  · rw [chainMoves_eq, List.getLast?_map, ha] <;> rfl
  · exact render_link (hcode := hcode) (hseed := hseed) c hstep
      (walk_fixed c.side c.C c.M a hmem) (exit_fixed c.side c.C c.M)

end

#check q6_to_chain
#check chain_to_firstProbe
#print axioms q6_to_chain
#print axioms chain_to_firstProbe

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain
open Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Construction.Prefix.ProbeState (State step)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
/-- Serial nonempty blocks join through their actual last and first moves. -/
theorem chain_flatMap_succ {α : Type} {R : α → α → Prop} :
    ∀ (n : Nat) (g : Fin (n + 1) → List α),
      (∀ j, List.IsChain R (g j)) → (∀ j, g j ≠ []) →
      (∀ (j : Fin n) a b, (g j.castSucc).getLast? = some a →
        (g j.succ).head? = some b → R a b) →
      List.IsChain R ((List.finRange (n + 1)).flatMap g) ∧
        ((List.finRange (n + 1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, hc, _, _ => by simpa [List.finRange_succ] using hc 0
  | n + 1, g, hc, hne, hs => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := chain_flatMap_succ n (fun j => g j.succ) (fun j => hc j.succ)
      (fun j => hne j.succ) (fun j a b ha hb => by
        have h := hs j.succ a b
        have he : j.succ.castSucc = j.castSucc.succ := Fin.ext (by simp)
        rw [he] at h
        exact h ha hb)
    have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
    rw [hl] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n + 2))).head? = some y := by
      cases he : g (1 : Fin (n + 2)) with
      | nil => exact absurd he (hne _)
      | cons y tail => exact ⟨y, rfl⟩
    have hh : ((List.finRange (n + 1)).flatMap (fun j => g j.succ)).head? =
        (g (1 : Fin (n + 2))).head? := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.head?_append]
      have h01 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := Fin.ext (by simp)
      rw [h01, hy]
      rfl
    refine ⟨List.isChain_append.mpr ⟨hc 0, ih.1, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [Option.mem_def] at ha hb
      have h := hs 0 a b
      have h0 : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext (by simp)
      have h1 : (0 : Fin (n + 1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1] at h
      exact h ha (hh.symm.trans hb)
    · rw [List.getLast?_append, ih.2]
      cases he : (g (Fin.last (n + 1))).getLast? with
      | none => exact False.elim (hne _ (List.getLast?_eq_none_iff.mp he))
      | some a => rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A genuine context row ends in the continue or terminal state prescribed by its height. -/
theorem context_row_done (c : ReceiverContext code) (k : Nat) (hk : k ≤ c.height) :
    (step (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
      (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2).2 =
      if k < c.height then .done false else .done true := by
  have hne : Tile.Construction.Probe.Word.rowWord c.fields.ds k ≠ [] := by
    intro he
    have hl := Tile.Construction.Probe.Word.rowWord_length c.fields.ds k
    rw [he] at hl
    exact c.fields.digits_nonempty (List.length_eq_zero_iff.mp hl.symm)
  have h := Tile.Construction.Probe.ForwardChain.lastPair_probeWord
      (Tile.Construction.Probe.Word.rowWord c.fields.ds k) hne
  change (step (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2).2 = _ at h
  have hv := Tile.Construction.Probe.Word.rowWord_val c.fields.ds k (by
    rw [Tile.Construction.Intake.Sites.height_val c]
    exact hk)
  rw [Tile.Construction.Intake.Sites.height_val c] at hv
  by_cases hlt : k < c.height
  · rw [if_pos hlt]
    have hb : (Tile.Construction.Probe.Word.decr true (Tile.Construction.Probe.Word.rowWord
        c.fields.ds k)).2 = false := by
      cases hb : (Tile.Construction.Probe.Word.decr true
          (Tile.Construction.Probe.Word.rowWord c.fields.ds k)).2
      · rfl
      · have hz := (Tile.Construction.Probe.Word.borrow_iff_zero _).mp hb
        omega
    exact h.trans (congrArg State.done hb)
  · rw [if_neg hlt]
    have hb : (Tile.Construction.Probe.Word.decr true (Tile.Construction.Probe.Word.rowWord
        c.fields.ds k)).2 = true :=
      (Tile.Construction.Probe.Word.borrow_iff_zero _).mpr (by omega)
    exact h.trans (congrArg State.done hb)


def probeFirst (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  (c.place (Position.translate
    (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
      ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
          (Tile.Construction.Probe.RowFrame.rowParity k)).origin
        (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length))
    (Tile.Checker.TreeStock.pos (-1) 1 1)),
    Tile.Construction.Prefix.ProbeTailDrivers.luS c.side
        (Tile.Construction.Probe.RowFrame.rowParity k) .head)

def probeLast (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  Tile.Construction.Probe.ForwardChain.placedMove c (Tile.Construction.Probe.RowFrame.rowOffset c.C
      c.M c.fields.ds k)
    (Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Prefix.ProbeStation.forkTile
          (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
          (Tile.Construction.Probe.RowFrame.rowParity k))
        (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
        (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2)

def resetFirst (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  Tile.Construction.Reset.ForwardChain.placedSourceMove c
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
    (Tile.Construction.Reset.TailHead.tailSourceMove (Tile.Construction.Probe.RowFrame.rowParity k)
        0)

def resetLast (c : ReceiverContext code) (k : Nat) : PhysicalMove 3 String :=
  Tile.Construction.Reset.ForwardChain.placedSourceMove c (Position.translate
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
    (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
      (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length : Int)))))
    (Tile.Construction.Reset.TailHead.headSourceMove (Tile.Construction.Probe.RowFrame.rowParity k)
        (Fin.last 50))

theorem context_probe_eq (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    c.probeMoves hcode hseed row =
      ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
          (Tile.Construction.Probe.RowFrame.rowParity row.val)).passSchedule
        (simulator code hcode hseed) .head (c.probeWord row.val)).map
          (Tile.Construction.Probe.ForwardChain.placedPlacement c
            (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)) := by
  unfold ReceiverContext.probeMoves Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
  rw [Tile.Construction.Reset.ForwardChain.offset_passSchedule (S := simulator code hcode hseed)
    (Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val))
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val) .head
        (c.probeWord row.val), List.map_map]
  rfl

theorem context_probe_head (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).head? = some (probeFirst c row.val) := by
  rw [context_probe_eq]
  have he : c.probeWord row.val = true :: Tile.Construction.Probe.RowFrame.probeTail c.fields.ds
      row.val := rfl
  rw [he, Tile.Construction.Probe.ForwardChain.probe_pass_head]
  rfl

theorem context_probe_last (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (c.probeMoves hcode hseed row).getLast? = some (probeLast c row.val) := by
  rw [context_probe_eq]
  have he : c.probeWord row.val = true :: (c.probeWord row.val).tail := rfl
  rw [he, Tile.Construction.Probe.ForwardChain.probe_pass_last]
  rfl

theorem context_reset_eq (c : ReceiverContext code) (row : Fin c.height) :
    c.resetMoves hcode hseed row =
      (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS (simulator code hcode hseed) c.side
        (Tile.Construction.Probe.RowFrame.rowParity row.val)
            (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val).length).map
          (Tile.Construction.Reset.ForwardChain.lanePlacement c
            (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds row.val)) := by
  unfold ReceiverContext.resetMoves Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
  rw [List.map_map]
  rfl

theorem context_reset_head (c : ReceiverContext code) (row : Fin c.height) :
    (c.resetMoves hcode hseed row).head? = some (resetFirst c row.val) := by
  rw [context_reset_eq, Tile.Construction.Reset.ForwardChain.reset_schedule_head]
  rfl

theorem context_reset_last (c : ReceiverContext code) (row : Fin c.height) :
    (c.resetMoves hcode hseed row).getLast? = some (resetLast c row.val) := by
  rw [context_reset_eq, Tile.Construction.Reset.ForwardChain.reset_schedule_last]
  rfl


theorem context_word_length (c : ReceiverContext code) :
    c.original.bits.length = c.C + 2 := by
  rw [c.word_eq]
  exact c.fields.full_length

private theorem finRange_first {n : Nat} (hn : 0 < n) :
    ∃ (i : Fin n) (rest : List (Fin n)), List.finRange n = i :: rest ∧ i.val = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst n
  exact ⟨0, (List.finRange m).map Fin.succ, List.finRange_succ, rfl⟩

/-- The first intake role is the original HEAD, for every actual context. -/
theorem intake_first_role (c : ReceiverContext code)
    (i : Fin (intakeRoles hcode hseed c).length) (hi : i.val = 0) :
    IsHeadRole ((intakeRoles hcode hseed c).get i) := by
  have hn : 0 < c.original.bits.length := by rw [context_word_length]; omega
  obtain ⟨col, cols, hcols, hcol⟩ := finRange_first hn
  have hh := congrArg List.head? (q6Moves_eq (hcode := hcode) (hseed := hseed) c col)
  rw [List.head?_map, Tile.Construction.Passes.Lift.SemanticWord.station_head] at hh
  have hpos : 0 < (c.q6Moves col).length := by
    cases he : c.q6Moves col with
    | nil => simp only [he, List.head?_nil] at hh; cases hh
    | cons a rest => simp only [he, List.length_cons]; omega
  obtain ⟨idx, idxs, hidxs, hidx⟩ := finRange_first hpos
  have hlist : ∃ rest, intakeRoles hcode hseed c =
      (ReceiverRole.q6 col idx) :: rest := by
    simp only [intakeRoles, hcols, List.flatMap_cons, hidxs, List.map_cons,
      List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hlist⟩ := hlist
  have he : (intakeRoles hcode hseed c).get i = .q6 col idx := by
    simp only [List.get_eq_getElem, hi, hlist, List.getElem_cons_zero]
  rw [he]
  exact ⟨hcol, hidx⟩

/-- An installed serial intake supplies the prescribed predecessor at every non-HEAD index. -/
theorem parents_of_chain (c : ReceiverContext code)
    (hc : List.IsChain (Link hcode hseed) (intakeScript hcode hseed c)) :
    ∀ i : Fin (intakeRoles hcode hseed c).length,
      IsHeadRole ((intakeRoles hcode hseed c).get i) ∨
      ∃ (e : Direction 3) (j : Fin (intakeRoles hcode hseed c).length), j.val < i.val ∧
        ((intakeRoles hcode hseed c).get j).move.1 =
          Position.translate e.step ((intakeRoles hcode hseed c).get i).move.1 ∧
        0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
          ((intakeRoles hcode hseed c).get i).move.2
          ((intakeRoles hcode hseed c).get j).move.2 e := by
  intro i
  by_cases hi : i.val = 0
  · exact Or.inl (intake_first_role c i hi)
  · right
    have hpos : 0 < i.val := by omega
    have hp : i.val - 1 + 1 = i.val := by omega
    have hlt : i.val - 1 < i.val := by omega
    have hc' : List.IsChain (fun a b : ReceiverRole hcode hseed c =>
        Link hcode hseed a.move b.move) (intakeRoles hcode hseed c) :=
      (List.isChain_map _).mp hc
    obtain ⟨e, he, hb⟩ := List.isChain_iff_getElem.mp hc' (i.val - 1) (by omega)
    refine ⟨e, ⟨i.val - 1, by omega⟩, hlt, ?_, ?_⟩
    · simpa only [List.get_eq_getElem, hp] using he.symm
    · simpa only [List.get_eq_getElem, hp] using hb


def apexTail (c : ReceiverContext code) : List (PhysicalMove 3 String) :=
  ((List.finRange 55).map (fun i =>
    (ReceiverRole.apex i : ReceiverRole hcode hseed c).move)) ++
      [(ReceiverRole.claim : ReceiverRole hcode hseed c).move]

/-- The existing APEX links and claim link form the entire installed terminal bridge. -/
theorem apex_tail_chain (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed) (apexTail (hcode := hcode) (hseed := hseed) c) := by
  have hc : List.IsChain (Link hcode hseed) ((List.finRange 55).map (fun i =>
      (ReceiverRole.apex i : ReceiverRole hcode hseed c).move)) := by
    refine List.isChain_iff_getElem.mpr ?_
    intro i hi
    simp only [List.length_map, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_finRange]
    exact Tile.Construction.Intake.ApexChain.apex_link c i hi
  exact Tile.Construction.Probe.StationChain.chain_join _ _ hc (List.isChain_singleton _)
    (Tile.Construction.Reset.ForwardChain.finMap_last 55 (by decide) _) rfl
    (Tile.Construction.Intake.ApexChain.claim_link c)

theorem intake_script_split (c : ReceiverContext code) :
    intakeScript hcode hseed c =
      ((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)) ++
        c.chainMoves ++
        ((List.range (c.height + 1)).flatMap (Tile.Construction.Intake.Sites.rowMoves hcode hseed
            c)) ++
        apexTail (hcode := hcode) (hseed := hseed) c := by
  unfold intakeScript
  rw [Tile.Construction.Intake.Sites.intakeRoles_eq]
  simp only [List.map_append, Tile.Construction.Intake.Sites.q6Roles_move]
  unfold Tile.Construction.Intake.Sites.p5Roles
  rw [List.map_append, Tile.Construction.Intake.Sites.map_get_comp c.chainMoves
    (fun i => (ReceiverRole.chain i : ReceiverRole hcode hseed c)) ReceiverRole.move (fun _ => rfl),
      Tile.Construction.Intake.Sites.rows_move]
  simp only [Tile.Construction.Intake.Sites.apexRoles, List.map_map, List.map_cons, List.map_nil,
    apexTail, List.append_assoc, Function.comp_def]


/-- A reset's launch position is the next row's actual first station. -/
theorem probe_first_succ (c : ReceiverContext code) (k : Nat) :
    probeFirst c (k + 1) =
      (c.place (Position.translate (Position.translate
        (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
        (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
          (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length : Int)))))
        (Tile.Checker.TreeStock.pos (-1) 18 1)),
        Tile.Construction.Prefix.ProbeTailDrivers.luS c.side
            (Tile.Construction.Probe.RowFrame.rowParity k).flip .head) := by
  apply Prod.ext
  · change c.place (Position.translate
      (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds (k + 1))
        ((Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS c.side
            (Tile.Construction.Probe.RowFrame.rowParity (k + 1))).origin
          (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds (k + 1)).length)) _) = _
    rw [Tile.Construction.Probe.RowFrame.rowOffset_succ,
        Tile.Construction.Probe.RowFrame.probeTail_length_succ]
    congr 1
    funext a
    simp only [Position.translate_apply]
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases a <;> dsimp
                        [Position.translate, Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS,
      Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.col,
          Tile.Checker.TreeStock.pos] <;> ring
  · change Tile.Construction.Prefix.ProbeTailDrivers.luS c.side
      (Tile.Construction.Probe.RowFrame.rowParity (k + 1)) .head = _
    rw [Tile.Construction.Probe.RowFrame.rowParity_succ]


/-- The terminal row's actual exit is the first APEX site and full tile. -/
theorem apex_zero_eq (c : ReceiverContext code) :
    (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move =
      (c.place (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds
          c.height)
        (Tile.Checker.TreeStock.pos 31 2 0)),
        Tile.Construction.Intake.TailConcrete.apexTile c.side
          (Tile.Construction.Prefix.ProbeTailDrivers.bitOf
              (Tile.Construction.Probe.RowFrame.rowParity c.height)) 0) := by
  apply Prod.ext
  · rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane]
    congr 1
    have hCnat : c.C + 2 = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
      change receiverC code.tiles.length + 2 = _
      unfold receiverC
      exact Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
    have hC : (c.C : Int) + 2 = Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
      unfold Tile.Construction.Chain.RetentionHome.Lz
      exact_mod_cast hCnat
    have hH : (c.height : Int) = Tile.Construction.Chain.RetentionHome.hz code.tiles.length := by
      change (receiverHeight code.tiles.length : Int) = _
      rw [Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
      rfl
    have hN := Tile.Construction.Probe.RowFrame.tail_length_of_coupling c.M c.fields.ds
        c.fields.probe_length c.height
    funext a
    fin_cases a <;> simp [Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply,
      Tile.Checker.TreeStock.pos, Tile.Construction.Intake.TailConcrete.apexOff,
          hN] <;> push_cast <;> omega
  · rfl


def rowBlock (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    List (PhysicalMove 3 String) :=
  c.probeMoves hcode hseed row ++
    if hr : row.val < c.height then c.resetMoves hcode hseed ⟨row.val, hr⟩ else []

theorem row_block_eq (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    rowBlock (hcode := hcode) (hseed := hseed) c row =
      Tile.Construction.Intake.Sites.rowMoves hcode hseed c row.val := by
  unfold rowBlock Tile.Construction.Intake.Sites.rowMoves ReceiverContext.probeMoves
      ReceiverContext.resetMoves
  split_ifs <;> rfl

theorem row_block_head (c : ReceiverContext code) (row : Fin (c.height + 1)) :
    (rowBlock (hcode := hcode) (hseed := hseed) c row).head? = some (probeFirst c row.val) := by
  rw [rowBlock, List.head?_append, context_probe_head]
  rfl

theorem row_block_last_of_lt (c : ReceiverContext code) (row : Fin (c.height + 1))
    (hr : row.val < c.height) :
    (rowBlock (hcode := hcode) (hseed := hseed) c row).getLast? = some (resetLast c row.val) := by
  rw [rowBlock, dif_pos hr, List.getLast?_append, context_reset_last]
  rfl

theorem row_block_last_final (c : ReceiverContext code) :
    (rowBlock (hcode := hcode) (hseed := hseed) c (Fin.last c.height)).getLast? =
      some (probeLast c c.height) := by
  rw [rowBlock, dif_neg (by simp), List.append_nil, context_probe_last]
  rfl

theorem row_blocks_eq (c : ReceiverContext code) :
    (List.finRange (c.height + 1)).flatMap (rowBlock (hcode := hcode) (hseed := hseed) c) =
      (List.range (c.height + 1)).flatMap (Tile.Construction.Intake.Sites.rowMoves hcode hseed
          c) := by
  calc
    _ = (List.finRange (c.height + 1)).flatMap
        (fun row => Tile.Construction.Intake.Sites.rowMoves hcode hseed c row.val) := by
      congr 1
      funext row
      exact row_block_eq c row
    _ = _ := Tile.Construction.Intake.Sites.finRange_flatMap _ _



theorem probe_to_reset (c : ReceiverContext code) (k : Nat) (hk : k < c.height) :
    Link hcode hseed (probeLast c k) (resetFirst c k) := by
  have hq := context_row_done c k (Nat.le_of_lt hk)
  rw [if_pos hk] at hq
  exact Tile.Construction.Reset.ProbeResetSeams.done_false_to_tail c
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
        (Tile.Construction.Probe.RowFrame.rowParity k)
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).1
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord k).tail).2 hq

theorem reset_to_probe (c : ReceiverContext code) (k : Nat) :
    Link hcode hseed (resetLast c k) (probeFirst c (k + 1)) := by
  rw [probe_first_succ]
  exact Tile.Construction.Reset.ProbeResetSeams.head50_to_flipped_lu c
    (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k)
      (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
        (-((Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length : Int)))))
    (Tile.Construction.Probe.RowFrame.rowParity k)

theorem probe_to_apex (c : ReceiverContext code) :
    Link hcode hseed (probeLast c c.height)
      (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move := by
  have hq := context_row_done c c.height (Nat.le_refl _)
  rw [if_neg (Nat.lt_irrefl _)] at hq
  rw [apex_zero_eq]
  exact Tile.Construction.Reset.ProbeResetSeams.done_true_to_apex c
    (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds c.height)
        (Tile.Construction.Probe.RowFrame.rowParity c.height)
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord c.height).tail).1
    (Tile.Construction.Probe.ForwardChain.lastPair .head true (c.probeWord c.height).tail).2 hq

private theorem intake_chain_of_parts (c : ReceiverContext code)
    (hstart : ∃ a b,
      ((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)).getLast? =
          some a ∧
      c.chainMoves.head? = some b ∧ Link hcode hseed a b)
    (hnext : ∃ a, c.chainMoves.getLast? = some a ∧ Link hcode hseed a (probeFirst c 0))
    (hreset : ∀ k, k < c.height → Link hcode hseed (probeLast c k) (resetFirst c k))
    (hrestart : ∀ k, k < c.height → Link hcode hseed (resetLast c k) (probeFirst c (k + 1)))
    (hfinal : Link hcode hseed (probeLast c c.height)
      (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move) :
    List.IsChain (Link hcode hseed) (intakeScript hcode hseed c) := by
  have hrow (row : Fin (c.height + 1)) :
      List.IsChain (Link hcode hseed) (rowBlock (hcode := hcode) (hseed := hseed) c row) := by
    unfold rowBlock
    by_cases hr : row.val < c.height
    · rw [dif_pos hr]
      exact Tile.Construction.Probe.StationChain.chain_join _ _
        (Tile.Construction.Reset.ForwardChain.context_probe_chain c row)
        (Tile.Construction.Reset.ForwardChain.context_reset_chain c ⟨row.val, hr⟩)
        (context_probe_last c row) (context_reset_head c ⟨row.val, hr⟩) (hreset row.val hr)
    · rw [dif_neg hr, List.append_nil]
      exact Tile.Construction.Reset.ForwardChain.context_probe_chain c row
  have hne (row : Fin (c.height + 1)) :
      rowBlock (hcode := hcode) (hseed := hseed) c row ≠ [] := by
    intro he
    have hh := row_block_head (hcode := hcode) (hseed := hseed) c row
    rw [he] at hh
    cases hh
  have hrows := chain_flatMap_succ c.height
    (rowBlock (hcode := hcode) (hseed := hseed) c) hrow hne (by
      intro j a b ha hb
      rw [row_block_last_of_lt c j.castSucc j.isLt, Option.some.injEq] at ha
      rw [row_block_head, Option.some.injEq] at hb
      subst a b
      exact hrestart j.val j.isLt)
  have hhead : ((List.finRange (c.height + 1)).flatMap
      (rowBlock (hcode := hcode) (hseed := hseed) c)).head? = some (probeFirst c 0) := by
    rw [List.finRange_succ, List.flatMap_cons, List.head?_append, row_block_head]
    rfl
  have hlast : ((List.finRange (c.height + 1)).flatMap
      (rowBlock (hcode := hcode) (hseed := hseed) c)).getLast? =
      some (probeLast c c.height) := hrows.2.trans (row_block_last_final c)
  obtain ⟨a, halast, hanext⟩ := hnext
  have hcr := Tile.Construction.Probe.StationChain.chain_join _ _
    (Tile.Construction.Chain.Render.chain_chain c) hrows.1 halast hhead hanext
  obtain ⟨a, b, ha, hb, hab⟩ := hstart
  have hcrhead : (c.chainMoves ++ (List.finRange (c.height + 1)).flatMap
      (rowBlock (hcode := hcode) (hseed := hseed) c)).head? = some b := by
    rw [List.head?_append, hb]
    rfl
  have hqcr := Tile.Construction.Probe.StationChain.chain_join _ _ (q6_chain c) hcr ha hcrhead hab
  have hqcrlast : (((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)) ++
      (c.chainMoves ++ (List.finRange (c.height + 1)).flatMap
        (rowBlock (hcode := hcode) (hseed := hseed) c))).getLast? =
      some (probeLast c c.height) := by
    rw [List.getLast?_append, List.getLast?_append, hlast]
    rfl
  have hapexhead : (apexTail (hcode := hcode) (hseed := hseed) c).head? =
      some (ReceiverRole.apex 0 : ReceiverRole hcode hseed c).move := by
    unfold apexTail
    rw [List.head?_append, Tile.Construction.Reset.ForwardChain.finMap_head 55 (by decide)]
    rfl
  have hall := Tile.Construction.Probe.StationChain.chain_join _ _ hqcr (apex_tail_chain c)
    hqcrlast hapexhead hfinal
  rw [intake_script_split, ← row_blocks_eq]
  simpa only [List.append_assoc] using hall


/-- The complete actual intake script is serial, through every family boundary. -/
theorem intake_chain (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed) (intakeScript hcode hseed c) := by
  refine intake_chain_of_parts c
    (Tile.Construction.Intake.ForwardBoundaries.q6_to_chain hcode hseed c) ?_
    (probe_to_reset c) (fun k _ => reset_to_probe c k) (probe_to_apex c)
  obtain ⟨a, b, ha, hb, hlink⟩ :=
    Tile.Construction.Intake.ForwardBoundaries.chain_to_firstProbe hcode hseed c
  rw [context_probe_head, Option.some.injEq] at hb
  rw [← hb] at hlink
  exact ⟨a, ha, hlink⟩

/-- Every non-HEAD intake entry has its earlier prescribed positive parent. -/
theorem intakeParents : IntakeParents code hcode hseed := by
  unfold IntakeParents Setting
  intro st placements run raw ancestry materials child c role hreg hclaim hselect hund
  exact parents_of_chain c (intake_chain c)

#print axioms context_row_done
#print axioms context_probe_head
#print axioms context_probe_last
#print axioms context_reset_head
#print axioms context_reset_last
#print axioms intake_first_role
#print axioms parents_of_chain
#print axioms chain_flatMap_succ
#print axioms apex_tail_chain
#print axioms intake_script_split
#print axioms probe_first_succ
#print axioms apex_zero_eq
#print axioms row_block_head
#print axioms row_blocks_eq
#print axioms intake_chain_of_parts
#print axioms probe_to_reset
#print axioms reset_to_probe
#print axioms probe_to_apex
#print axioms intake_chain
#check intakeParents
#print axioms intakeParents
end
end Tile.Construction.Intake.Parents
