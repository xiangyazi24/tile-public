/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.OmegaKeptSupportProjection
public import Mathlib.Data.Nat.Nth

@[expose] public section


/-! Order-preserving restriction of a placement history to a kept set
(`docs/r5-m3-tower-limit-proof.md` §3, HSE S6, generic aTAM part).

The `j`th retained placement is the source placement at time `Nat.nth keep j`,
and the source time `n` of a kept event has retained index `Nat.count keep n`.
* finite runs: the retained list of the finite causal sandwich is indexed this way;
* omega traces with infinitely many kept events: the retained prefix cores
  `prefixCore (nth keep j)` form a new omega sequence whose fixed placement
  trace is `trace.placement ∘ nth keep`;
* omega traces with finitely many kept events: one retained prefix core is final. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarKeptTrace
open Tile.ATAM Tile.ATAM.System Tile.ATAM.System.OmegaCausalProjection
open Classical
noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label}

/-- The kept times below `n`, in increasing order, are `nth keep j` for `j < count keep n`. -/
theorem filter_range_eq (p : ℕ → Prop) (n : ℕ) :
    (List.range n).filter (fun m => decide (p m)) =
      (List.range (Nat.count p n)).map (Nat.nth p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih,Nat.count_succ]
    by_cases h : p n
    · simp only [h,decide_true,List.filter_cons_of_pos,List.filter_nil,if_true]
      rw [List.range_succ,List.map_append,List.map_singleton,Nat.nth_count h]
    · simp [h]

theorem map_ofFn_fin_val (n : ℕ) :
    List.map Fin.val (List.ofFn fun i : Fin n => i) = List.range n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ']
      simp only [List.map_append, List.map_singleton,
        Fin.val_last, List.concat_eq_append, List.range_succ]
      have hcast :
          List.map (@Fin.val (n + 1))
              (List.ofFn fun i : Fin n => i.castSucc) =
            List.map (@Fin.val n) (List.ofFn fun i : Fin n => i) := by
        rw [List.ofFn_comp']
        simp only [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact Fin.val_castSucc i
      rw [hcast]
      exact congrArg (fun values => values ++ [n]) ih

/-! ## Finite runs -/

section Finite
variable (placements : List S.Placement) (keep : Finset (S.PlacementOccurrence placements))

/-- The kept source times of a finite run, as a predicate on `ℕ`. -/
def keepNat (n : ℕ) : Prop := ∃ h : n < placements.length, (⟨n,h⟩ : Fin placements.length) ∈ keep

theorem keepNat_lt {n : ℕ} (h : keepNat placements keep n) : n < placements.length := h.1

/-- The retained occurrences of a finite run, by their source indices. -/
theorem retained_vals :
    ((List.ofFn fun i : Fin placements.length => i).filter
        (fun o => decide (o ∈ keep))).map Fin.val =
      (List.range placements.length).filter (fun n => decide (keepNat placements keep n)) := by
  rw [← map_ofFn_fin_val placements.length,List.filter_map]
  congr 1
  apply List.filter_congr
  intro o _
  simp only [Function.comp,keepNat]
  apply decide_eq_decide.mpr
  exact ⟨fun h => ⟨o.isLt,h⟩,fun ⟨_,h⟩ => h⟩

theorem retainedPlacements_def :
    S.retainedPlacements placements keep =
      ((List.ofFn fun i : Fin placements.length => i).filter
        (fun o => decide (o ∈ keep))).map (fun o => placements.get o) := rfl

theorem length_retainedPlacements :
    (S.retainedPlacements placements keep).length =
      Nat.count (keepNat placements keep) placements.length := by
  rw [retainedPlacements_def,List.length_map]
  have := congrArg List.length (retained_vals placements keep)
  rw [List.length_map,filter_range_eq,List.length_map,List.length_range] at this
  exact this

/-- The `j`th retained placement is the source placement at time `nth keep j`. -/
theorem getElem?_retainedPlacements (j : ℕ)
    (hj : j < Nat.count (keepNat placements keep) placements.length) :
    (S.retainedPlacements placements keep)[j]? =
      placements[Nat.nth (keepNat placements keep) j]? := by
  have hlen := length_retainedPlacements placements keep
  have hj' : j < (S.retainedPlacements placements keep).length := hlen ▸ hj
  rw [List.getElem?_eq_getElem hj']
  have hvals := retained_vals placements keep
  rw [filter_range_eq] at hvals
  set F := (List.ofFn fun i : Fin placements.length => i).filter (fun o => decide (o ∈ keep))
  have hF : j < F.length := by
    rw [retainedPlacements_def,List.length_map] at hj'
    exact hj'
  have hval : (F[j]'hF).val = Nat.nth (keepNat placements keep) j := by
    have e := congrArg (fun l => l[j]?) hvals
    rw [List.getElem?_map,List.getElem?_eq_getElem hF,List.getElem?_map,
      List.getElem?_range hj] at e
    simpa using e
  have hget : (S.retainedPlacements placements keep)[j]'hj' = placements.get (F[j]'hF) := by
    simp only [retainedPlacements_def,List.getElem_map,F]
  rw [hget,← hval,List.get_eq_getElem,List.getElem?_eq_getElem (F[j]'hF).isLt]

end Finite

/-! ## Omega traces -/

section Omega
variable {start : S.State} {source : S.OmegaSequence start}
  (trace : OmegaPlacementTrace S source)
  (certificate : OmegaPlacementDependencyCertificate trace)
  (keep : ℕ → Prop) (hclosed : certificate.DownwardClosed keep)

theorem retained_eq_nth (n : ℕ) :
    OmegaCausalProjection.retainedPlacements trace keep n =
      (List.range (Nat.count keep n)).map (fun j => trace.placement (Nat.nth keep j)) := by
  unfold OmegaCausalProjection.retainedPlacements
  change ((List.range n).filter (fun m => decide (keep m))).map trace.placement = _
  rw [filter_range_eq,List.map_map]
  rfl

/-- The last placement of a snoc run is enabled at the preceding state and
produces exactly the final state. -/
theorem snoc_attach {first middle finish : S.State} {xs : List S.Placement}
    {placement : S.Placement} (left : S.PlacementRun first xs middle)
    (right : S.PlacementRun first (xs ++ [placement]) finish) :
    ∃ enabled : S.CanAttach middle placement.position placement.tile,
      finish = S.attachState middle placement.position placement.tile enabled := by
  rcases right.splitAppend S xs [placement] with ⟨split,leading,suffix⟩
  have hsplit : split = middle := leading.final_unique S left
  subst split
  cases suffix with
  | @cons _ _ _ _ enabled tail =>
    exact ⟨enabled,((PlacementRun.nil_iff S _ _).mp tail)⟩

/-- The retained prefix core after `j` kept events. -/
def keptState (j : ℕ) : S.State :=
  prefixCore trace certificate keep hclosed (Nat.nth keep j)

theorem keptRun (hinf : (Set.ofPred keep).Infinite) (j : ℕ) :
    S.PlacementRun start ((List.range j).map fun i => trace.placement (Nat.nth keep i))
      (keptState trace certificate keep hclosed j) := by
  have run := prefixCore_retainedRun trace certificate keep hclosed (Nat.nth keep j)
  rw [retained_eq_nth,Nat.count_nth_of_infinite hinf] at run
  exact run

theorem keptState_zero (hinf : (Set.ofPred keep).Infinite) :
    keptState trace certificate keep hclosed 0 = start := by
  have run := keptRun trace certificate keep hclosed hinf 0
  simp only [List.range_zero,List.map_nil] at run
  exact (PlacementRun.nil_iff S _ _).mp run

theorem keptStep (hinf : (Set.ofPred keep).Infinite) (j : ℕ) :
    ∃ enabled : S.CanAttach (keptState trace certificate keep hclosed j)
        (trace.placement (Nat.nth keep j)).position (trace.placement (Nat.nth keep j)).tile,
      keptState trace certificate keep hclosed (j+1) =
        S.attachState (keptState trace certificate keep hclosed j)
          (trace.placement (Nat.nth keep j)).position
          (trace.placement (Nat.nth keep j)).tile enabled := by
  have right := keptRun trace certificate keep hclosed hinf (j+1)
  rw [List.range_succ,List.map_append,List.map_singleton] at right
  exact snoc_attach (keptRun trace certificate keep hclosed hinf j) right

/-- The retained omega sequence of an infinitely kept trace. -/
def keptSequence (hinf : (Set.ofPred keep).Infinite) : S.OmegaSequence start where
  state := keptState trace certificate keep hclosed
  start := keptState_zero trace certificate keep hclosed hinf
  step j := by
    obtain ⟨enabled,heq⟩ := keptStep trace certificate keep hclosed hinf j
    rw [heq]
    exact S.canAttach_oneStep _ _ _ enabled

/-- Its fixed placement trace is the source trace at the kept times. -/
def keptTrace (hinf : (Set.ofPred keep).Infinite) :
    OmegaPlacementTrace S (keptSequence trace certificate keep hclosed hinf) where
  placement j := trace.placement (Nat.nth keep j)
  enabled j := Classical.choose (keptStep trace certificate keep hclosed hinf j)
  state_succ j := Classical.choose_spec (keptStep trace certificate keep hclosed hinf j)

theorem keptTrace_placement (hinf : (Set.ofPred keep).Infinite) (j : ℕ) :
    (keptTrace trace certificate keep hclosed hinf).placement j =
      trace.placement (Nat.nth keep j) := rfl

/-- With finitely many kept events, one retained prefix core carries them all. -/
theorem finite_kept_bound (hfin : (Set.ofPred keep).Finite) :
    ∃ N : ℕ, ∀ n, keep n → n < N := by
  obtain ⟨M,hM⟩ := hfin.bddAbove
  exact ⟨M+1,fun n hn => Nat.lt_succ_of_le (hM hn)⟩

theorem finiteRun (N : ℕ) :
    S.PlacementRun start
      ((List.range (Nat.count keep N)).map fun j => trace.placement (Nat.nth keep j))
      (prefixCore trace certificate keep hclosed N) := by
  have run := prefixCore_retainedRun trace certificate keep hclosed N
  rw [retained_eq_nth] at run
  exact run

end Omega

end

end Tile.Section4.Round3.R5StarKeptTrace

#print axioms Tile.Section4.Round3.R5StarKeptTrace.getElem?_retainedPlacements
#print axioms Tile.Section4.Round3.R5StarKeptTrace.keptTrace
#print axioms Tile.Section4.Round3.R5StarKeptTrace.finiteRun
