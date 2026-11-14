/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOutgoingFrames
import Tile.Section4.Round3.R5StarTravelWord
import Tile.Section4.Round3.R5StarDelayCube

/-! # The piece ↔ leg ↔ pass table of an outgoing chain

`docs/r5-transport-proof.md` §2.1 (the piece/leg/pass table) and §2.3 (CrossFace), in the form
the outgoing invariant `O` of `R5StarOutgoingEnvelope` consumes.

FAN bay `bay` launches chain `k = chainId bay ∈ {0, 1, 3}`; its legs are
`R5ChainFootprint.chain0/chain1/chain3` (`chainOf n bay`), and `segs bay` names, leg by leg,
the source pieces that run on that leg:

| bay | `segs bay` |
|---|---|
| 0 | `out, lift, trv 0, trv 1, tdn` |
| 1 | `out, lift, trv 0, dly 1, trv 1, trv 2, tdn` |
| 2 | `out, lift, trv 0, dly 1, trv 1, tdm 2, dly 2, trv 2, dly 3, trv 3, trv 4, tdn` |

`trv j` is TRAVEL stage `j` (pass index = the pass `q`), `dly j` the DELAY run entering stage
`j` (pass index = generation), `tdm j` chain 3's TDM passes entering stage `j`'s DELAY, `tdn`
the final TDN passes (pass index = `pass − off_k`).

* `legAt_lo`, `out_leg`, `lift_leg`, `trv_leg`, `dly_leg`, `tdm_leg`, `tdn_leg`: the pass range
  `[0, hi]` and the step `dz` of each kind; TRAVEL `hi` is the stage value
  `R5StarTravelWord.stageVal n k j` (`V_j`), DELAY `hi` is `dlyLast n`, TDN `hi = 11 − off_k`.
* `seam`: every non-DELAY leg's pass `hi + 1` is the next leg's pass `0`
  (`(legFrame ℓ hi).shift (0, 17, ℓ.dz) = legFrame ℓ' 0`: the source handoff shift is always
  `(0, 17, dz)`); `dly_turn`: a DELAY leg turns into the next leg (`delay_turn`).
* `next_out`, `next_lift`, `next_trv`, `next_dly`, `next_tdm`: the kind of the next leg; after
  TRAVEL stage `j` it is fixed by the program key `prog (slot k j + 1)` (`afterTrv`).
* **`crossFace`** (§2.3 CrossFace): a crossing site whose leg is a leg of chain `chainId bay`
  crosses the face `faceIdx (slotSite bay)`.

All facts are about the literal leg lists; the proofs are `ring`/`omega` on the `ScaleR5`
closed forms, no enumeration of states, stock or labels. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOutgoingLegs
open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.R5ChainFootprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast
  yF Rz T1 T31 T32 T33)
open Tile.Section4.Round3.RetentionR5Home (Leg Lz hz Site)
open Tile.Section4.Round3.R5StarOutgoingFrames (legFrame legFrame_seam turnPoint ptOf)
open Tile.Section4.Round3.R5StarTravelWord (stageVal chainVals slot)
open Tile.Section4.Round3.R5TravelRouteOK (prog PK)

/-! ## 1. Segments -/

/-- The source pieces running on one leg of an outgoing chain. -/
inductive Seg
  | out
  | lift
  | trv (j : ℕ)
  | dly (j : ℕ)
  | tdm (j : ℕ)
  | tdn
  deriving DecidableEq

/-- The legs of the chain of bay `bay`. -/
def chainOf (n : ℕ) : Fin 3 → List ChainLeg
  | 0 => chain0 n
  | 1 => chain1 n
  | 2 => chain3 n

/-- The segments of the chain of bay `bay`, one per leg. -/
def segs : Fin 3 → List Seg
  | 0 => [.out, .lift, .trv 0, .trv 1, .tdn]
  | 1 => [.out, .lift, .trv 0, .dly 1, .trv 1, .trv 2, .tdn]
  | 2 => [.out, .lift, .trv 0, .dly 1, .trv 1, .tdm 2, .dly 2, .trv 2, .dly 3, .trv 3, .trv 4, .tdn]

/-- A placeholder leg (never read inside the range). -/
def noLeg : ChainLeg := ⟨⟨0, 0, 0, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩

/-- The chain leg of index `idx`. -/
def chainLegAt (n : ℕ) (bay : Fin 3) (idx : ℕ) : ChainLeg := (chainOf n bay).getD idx noLeg

/-- The leg of index `idx`. -/
def legAt (n : ℕ) (bay : Fin 3) (idx : ℕ) : Leg := (chainLegAt n bay idx).leg

/-- The segment of index `idx`. -/
def segAt (bay : Fin 3) (idx : ℕ) : Seg := (segs bay).getD idx .tdn

/-- The number of legs. -/
def len (bay : Fin 3) : ℕ := (segs bay).length

theorem chainOf_length (n : ℕ) (bay : Fin 3) : (chainOf n bay).length = len bay := by
  fin_cases bay <;> rfl

theorem len_eq (bay : Fin 3) : len bay = if bay.val = 0 then 5 else if bay.val = 1 then 7 else 12 := by
  fin_cases bay <;> rfl

/-- The TDN pass offset of bay `bay` (`TravelTrvR5Key.receiver tdn0/tdn1/tdn3`). -/
def tdnOff (bay : Fin 3) : ℕ := if bay.val = 0 then 0 else if bay.val = 1 then 3 else 9

theorem chainLegAt_mem (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainLegs n := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  have hm : chainLegAt n bay idx ∈ chainOf n bay := by
    unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'
  fin_cases bay <;> simp only [chainLegs, List.mem_append] <;> simp only [chainOf] at hm <;> tauto

/-- A tactic block: split on the bay and the index, and evaluate the literal lists. -/
macro "legcases" bay:ident idx:ident h:ident : tactic =>
  `(tactic| (fin_cases $bay:ident <;> simp only [len, segs, List.length_cons, List.length_nil] at $h:ident <;>
    interval_cases $idx:ident <;>
    simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
      List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))

/-! ## 2. Pass ranges and steps -/

theorem legAt_lo (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) : (legAt n bay idx).lo = 0 := by
  legcases bay idx h

theorem kind_std (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hd : ∀ j, segAt bay idx ≠ .dly j) :
    (chainLegAt n bay idx).kind = .std := by
  legcases bay idx h <;> first | rfl | exact absurd rfl (hd _)

theorem out_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .out) :
    idx = 0 ∧ (legAt n bay idx).hi = 0 ∧ (legAt n bay idx).dz = 0 := by
  legcases bay idx h <;> simp_all

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  legcases bay idx h <;> simp_all

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ R5StarDelayCube.delayLegs n := by
  legcases bay idx h <;> simp_all [R5StarDelayCube.delayLegs]

theorem tdm_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .tdm j) :
    (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = -7 := by
  legcases bay idx h <;> simp_all

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz = -7 := by
  legcases bay idx h <;> simp_all [tdnOff, len, segs]

/-- The stage values as integers (`h ≥ R + 16`, no truncation). -/
theorem stageVal_cast (n : ℕ) (bay : Fin 3) (j : ℕ) (hj : j < (chainVals n (Tile.Section4.U4.FanStructuralWord.chainId bay)).length) :
    (stageVal n (Tile.Section4.U4.FanStructuralWord.chainId bay) j : ℤ) =
      ((chainVals n (Tile.Section4.U4.FanStructuralWord.chainId bay)).getD j 0 : ℤ) := by
  rw [R5StarTravelWord.stageVal_eq_chain n _ j hj]


local notation "chainK" => Tile.Section4.U4.FanStructuralWord.chainId

/-- A tactic block like `legcases` that leaves the hypotheses alone. -/
macro "legcases'" bay:ident idx:ident h:ident : tactic =>
  `(tactic| (fin_cases $bay:ident <;> simp only [len, segs, List.length_cons, List.length_nil] at $h:ident <;>
    interval_cases $idx:ident))

/-- TRAVEL legs: pass range `[0, V_j]` (`V_j = stageVal n k j`), no `z` step. -/
theorem trv_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    j < (chainVals n (chainK bay)).length ∧
      (legAt n bay idx).hi = (stageVal n (chainK bay) j : ℤ) ∧ (legAt n bay idx).dz = 0 := by
  have hR := ScaleR5.passRows_add_le_height n (ScaleR5.widths n).1 (ScaleR5.widths n).2
  legcases' bay idx h
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs
       subst hs
       refine ⟨?_, ?_, rfl⟩
       · simp [chainVals, ScaleR5.counters, Tile.Section4.U4.FanStructuralWord.chainId]
       · rw [R5StarTravelWord.stageVal_eq_chain n _ _
           (by simp [chainVals, ScaleR5.counters, Tile.Section4.U4.FanStructuralWord.chainId])]
         simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, chainVals, ScaleR5.counters,
           Tile.Section4.U4.FanStructuralWord.chainId, Rz, hz, ScaleR5.heightR5]
         all_goals omega)

/-! ## 3. Seams -/

/-- **Seam**: a non-DELAY leg's pass `hi + 1` (the source handoff shift `(0, 17, dz)` of its
last pass) is the next leg's pass `0`. -/
theorem seam (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) (b : Position 3) (s : ℕ) :
    (legFrame n b s (legAt n bay idx) (legAt n bay idx).hi).shift
        (Tile.Checker.TreeStock.pos 0 17 (legAt n bay idx).dz) =
      legFrame n b s (legAt n bay (idx + 1)) 0 := by
  have h' : idx ≤ len bay - 2 := by omega
  legcases' bay idx h'
  all_goals first
    | exact absurd rfl (hd _)
    | (apply legFrame_seam <;>
        simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, Tile.Checker.TreeStock.pos,
          yF, Rz, hz] <;> ring)

/-- **DELAY turn**: a DELAY leg turns into the next leg (`R5StarOutgoingFrames.delay_turn`'s
two premises). -/
theorem dly_turn (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ (legAt n bay (idx + 1)).j = (legAt n bay idx).j + 1 ∧
      (legAt n bay idx).place 0 (ptOf (turnPoint n)) = (legAt n bay (idx + 1)).place 0 (0, 0, 0) := by
  legcases' bay idx h
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (refine ⟨by simp [len, segs], by simp only [legAt, chainLegAt, chainOf, chain1, chain3,
          List.getD_cons_succ, List.getD_cons_zero], ?_⟩
       simp only [legAt, chainLegAt, chainOf, chain1, chain3, List.getD_cons_succ,
          List.getD_cons_zero]
       refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
         simp [Leg.place, ptOf, turnPoint, Tile.Checker.TreeStock.pos, ScaleR5.rot, ScaleR5.rot1,
           ScaleR5.px, T1, T31, T32, T33] <;> ring)

/-! ## 4. The order of the segments -/

theorem seg_zero (bay : Fin 3) : segAt bay 0 = .out := by fin_cases bay <;> rfl
theorem seg_one (bay : Fin 3) : segAt bay 1 = .lift := by fin_cases bay <;> rfl
theorem seg_two (bay : Fin 3) : segAt bay 2 = .trv 0 := by fin_cases bay <;> rfl
theorem len_ge (bay : Fin 3) : 5 ≤ len bay := by fin_cases bay <;> decide

/-- After DELAY `j` comes TRAVEL stage `j`. -/
theorem next_dly (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .trv j := by
  legcases' bay idx h
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.dly.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TDM `j` comes DELAY `j`. -/
theorem next_tdm (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .tdm j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .dly j := by
  legcases' bay idx h
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.tdm.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TRAVEL stage `j`: the program key of slot `slot k j + 1` names the next leg (a
non-final stage) or the stage is the chain's last and TDN follows. -/
theorem next_trv (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    idx + 1 < len bay ∧
      ((j + 1 < (chainVals n (chainK bay)).length ∧
          ((prog (slot (chainK bay) j + 1) = some .n ∧ segAt bay (idx + 1) = .trv (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .dly ∧ segAt bay (idx + 1) = .dly (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .tdm ∧ segAt bay (idx + 1) = .tdm (j + 1)))) ∨
       (j + 1 = (chainVals n (chainK bay)).length ∧ segAt bay (idx + 1) = .tdn ∧
          ∃ pk, prog (slot (chainK bay) j + 1) = some pk ∧ pk.isTdn = true ∧
            ∃ hoff : tdnOff bay < 12,
              Tile.Section4.U4.TravelTrvR5Key.receiver (R5TravelRouteOK.exitKey pk false) =
                .tdn ⟨tdnOff bay, hoff⟩)) := by
  legcases' bay idx h
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs;
       subst hs
       refine ⟨by simp [len, segs], ?_⟩
       first
         | (left; refine ⟨by simp [chainVals, ScaleR5.counters,
              Tile.Section4.U4.FanStructuralWord.chainId], ?_⟩
            first
              | (left; exact ⟨rfl, rfl⟩)
              | (right; left; exact ⟨rfl, rfl⟩)
              | (right; right; exact ⟨rfl, rfl⟩))
         | (right; exact ⟨by simp [chainVals, ScaleR5.counters,
              Tile.Section4.U4.FanStructuralWord.chainId], rfl, _, rfl, rfl, by decide, rfl⟩))

/-! ## 5. CrossFace -/

/-- **CrossFace** (§2.3): if a crossing site's leg is a leg of the chain of bay `bay`, the site
crosses the face of that chain (`faceIdx (slotSite bay)`: `0, 1, 3`). -/
theorem crossFace (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : R5ChainCrossSplit.siteLeg n s' = l) :
    RetentionR5Commit.faceIdx s' = RetentionR5Commit.faceIdx (R5ServiceInstallLayout.slotSite bay) := by
  subst hs
  fin_cases bay <;> cases s' <;>
    simp [chainOf, chain0, chain1, chain3, R5ChainCrossSplit.siteLeg] at hl ⊢ <;> rfl

/-- CrossFace in the form of `RetentionR5Commit.face`: the face of the crossing is the exit
side of the bay. -/
theorem crossFace_exit (n : ℕ) (bay : Fin 3) {l : ChainLeg} (hl : l ∈ chainOf n bay) {s' : Site}
    (hs : R5ChainCrossSplit.siteLeg n s' = l) (side : Fin 4) :
    RetentionR5Commit.face side s' = R5ServiceInstallLayout.exitSide side bay := by
  simp only [RetentionR5Commit.face, R5ServiceInstallLayout.exitSide, crossFace n bay hl hs]

theorem chainLegAt_mem_chainOf (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainOf n bay := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'

end Tile.Section4.Round3.R5StarOutgoingLegs

#print axioms Tile.Section4.Round3.R5StarOutgoingLegs.chainLegAt_mem
#print axioms Tile.Section4.Round3.R5StarOutgoingLegs.trv_leg
#print axioms Tile.Section4.Round3.R5StarOutgoingLegs.seam
#print axioms Tile.Section4.Round3.R5StarOutgoingLegs.dly_turn
#print axioms Tile.Section4.Round3.R5StarOutgoingLegs.next_trv
#print axioms Tile.Section4.Round3.R5StarOutgoingLegs.crossFace
#print axioms Tile.Section4.Round3.R5StarOutgoingLegs.crossFace_exit
