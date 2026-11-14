/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarAdm0
import Tile.Section4.Round3.R5StarKeptTrace

/-! The kept sub-history of an actual source history
(`docs/r5-m3-tower-limit-proof.md` §3, HSE S6).

Given a source history of X with its raw skeleton and a set of occurrences
closed under raw birth parents, the kept occurrences, in their original
order, form an actual source history of a state H. Its occurrences are in
bijection with the kept ones; the kept occurrence of rank `n` has new rank
`Nat.count (KeepRank keep) n`, which is strictly monotone on kept ranks, and
the same placement. Finite and omega histories are both covered; an omega
history with finitely many kept births gives a finite history. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarKeptHistory
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarKeptTrace
open Tile.ATAM.System Tile.ATAM.System.OmegaCausalProjection
open Classical
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## Counting lemmas -/

/-- `nth p j`, for `j < count p N`, is a `p`-time below `N`. -/
theorem nth_spec_of_lt_count (p : ℕ → Prop) {N j : ℕ} (hj : j < Nat.count p N) :
    Nat.nth p j < N ∧ p (Nat.nth p j) := by
  have hL := filter_range_eq p N
  have hmem : Nat.nth p j ∈ (List.range N).filter (fun m => decide (p m)) := by
    rw [hL]
    exact List.mem_map_of_mem (List.mem_range.mpr hj)
  rw [List.mem_filter] at hmem
  exact ⟨List.mem_range.mp hmem.1,of_decide_eq_true hmem.2⟩

/-- `count p (nth p j) = j` for `j < count p N`. -/
theorem count_nth_of_lt_count (p : ℕ → Prop) {N j : ℕ} (hj : j < Nat.count p N) :
    Nat.count p (Nat.nth p j) = j := by
  have hL := filter_range_eq p N
  have hnd : ((List.range (Nat.count p N)).map (Nat.nth p)).Nodup := by
    rw [← hL]
    exact List.nodup_range.filter _
  obtain ⟨hlt,hp⟩ := nth_spec_of_lt_count p hj
  have hc : Nat.count p (Nat.nth p j) < Nat.count p N := Nat.count_strict_mono hp hlt
  exact List.inj_on_of_nodup_map hnd (List.mem_range.mpr hc) (List.mem_range.mpr hj)
    (Nat.nth_count hp)

/-! ## Generic source-history facts -/

section Generic
variable {X : (simulator code hcode hseed).State}

/-- Every final cell is a seed cell or the site of an occurrence. -/
theorem seed_or_occurrence (history : SourceHistory code hcode hseed X)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : X.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left
      rw [← seedState_raw]
      exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]
        exact hpos
      · change (placements.get i).tile = t
        rw [hi]
        exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-- A strictly earlier occurrence is placed in the finite past. -/
theorem placement_mem_placementsBefore (history : SourceHistory code hcode hseed X)
    {a b : history.NonseedOccurrence} (h : history.rank a < history.rank b) :
    history.placement a ∈ history.placementsBefore b := by
  cases history with
  | finite placements run =>
    change placements.get a ∈ placements.take b.val
    have ha : a.val < (placements.take b.val).length := by
      rw [List.length_take]
      exact lt_min h a.isLt
    rw [List.mem_iff_getElem]
    exact ⟨a.val,ha,by simp only [List.getElem_take]; rfl⟩
  | omega source trace finish_eq =>
    change trace.placement a ∈ trace.prefixPlacements b
    unfold OmegaPlacementTrace.prefixPlacements
    exact List.mem_ofFn.mpr ⟨⟨a,h⟩,rfl⟩

end Generic

/-! ## The kept set and the result structure -/

section Kept
variable {X : (simulator code hcode hseed).State} (history : SourceHistory code hcode hseed X)

/-- Kept birth ranks. -/
def KeepRank (keep : history.NonseedOccurrence → Prop) (n : ℕ) : Prop :=
  ∃ x : history.NonseedOccurrence, history.rank x = n ∧ keep x

/-- Closure of a kept set under raw birth parents. -/
def ParentClosed (raw : RawSkeleton history) (keep : history.NonseedOccurrence → Prop) : Prop :=
  ∀ child, keep child → ∀ parent : history.NonseedOccurrence,
    (raw.parent child).atom.ref = .birth (history.rank parent) → keep parent

/-- An actual source history of the kept occurrences, in their original order. -/
structure KeptHistory (keep : history.NonseedOccurrence → Prop) where
  state : (simulator code hcode hseed).State
  hist : SourceHistory code hcode hseed state
  occ : ∀ x, keep x → hist.NonseedOccurrence
  occ_rank : ∀ x hx, hist.rank (occ x hx) = Nat.count (KeepRank history keep) (history.rank x)
  occ_placement : ∀ x hx, hist.placement (occ x hx) = history.placement x
  src : hist.NonseedOccurrence → history.NonseedOccurrence
  src_keep : ∀ y, keep (src y)
  occ_src : ∀ y, occ (src y) (src_keep y) = y

end Kept

/-! ## Support edges from the raw parents -/

section Support

theorem threshold_of_parent {X : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed X} {child : history.NonseedOccurrence}
    (pp : history.PositiveParent child) :
    ThresholdRouteStep (simulator code hcode hseed).temperature
      (simulator code hcode hseed).glue.interactionLaw (pp.atom.position,pp.atom.tile)
      ((history.placement child).position,(history.placement child).tile) := by
  refine ⟨pp.direction,pp.adjacent,?_⟩
  rw [R5StarConstruction.simulator_temperature]
  exact pp.positive

theorem finite_edge {X : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements X}
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (pp : (SourceHistory.finite placements run).PositiveParent child) :
    ∃ edge : (simulator code hcode hseed).CertifiedSupportEdge
        (simulator code hcode hseed).seedState placements child,
      ∀ o, edge.parent.occurrence? = some o → pp.atom.ref = .birth o.val := by
  have hthr := threshold_of_parent pp
  rcases hr : pp.atom.ref with q | n
  · have hb := pp.atom.bound
    rw [hr] at hb
    obtain ⟨hq,hseedq⟩ := hb
    refine ⟨⟨.initial (pp.atom.position,pp.atom.tile) ?_,hthr⟩,?_⟩
    · rw [seedState_raw,← hq]
      exact hseedq
    · intro o ho
      simp [PlacementSupportParent.occurrence?] at ho
  · have hb := pp.atom.bound
    rw [hr] at hb
    have he := pp.atom.earlier
    rw [hr] at he
    change (placements[n]?.map fun pl => (pl.position,pl.tile)) =
      some (pp.atom.position,pp.atom.tile) at hb
    have hn : n < placements.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hcon)] at hb
      cases hb
    rw [List.getElem?_eq_getElem hn] at hb
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hb
    refine ⟨⟨.prior ⟨n,hn⟩ he,?_⟩,?_⟩
    · change ThresholdRouteStep _ _ ((placements.get ⟨n,hn⟩).position,
        (placements.get ⟨n,hn⟩).tile) _
      rw [List.get_eq_getElem,hb.1,hb.2]
      exact hthr
    · intro o ho
      simp only [PlacementSupportParent.occurrence?,Option.some.injEq] at ho
      rw [← ho]

theorem omega_edge {X : (simulator code hcode hseed).State}
    {source : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState}
    {trace : OmegaPlacementTrace (simulator code hcode hseed) source}
    {finish_eq : source.limitState (simulator code hcode hseed) = X}
    (child : (SourceHistory.omega source trace finish_eq).NonseedOccurrence)
    (pp : (SourceHistory.omega source trace finish_eq).PositiveParent child) :
    ∃ edge : OmegaCertifiedSupportEdge trace child,
      ∀ o, edge.parent.occurrence? = some o → pp.atom.ref = .birth o := by
  have hthr := threshold_of_parent pp
  rcases hr : pp.atom.ref with q | n
  · have hb := pp.atom.bound
    rw [hr] at hb
    obtain ⟨hq,hseedq⟩ := hb
    refine ⟨⟨.initial (pp.atom.position,pp.atom.tile) ?_,hthr⟩,?_⟩
    · rw [seedState_raw,← hq]
      exact hseedq
    · intro o ho
      simp [OmegaSupportParent.occurrence?] at ho
  · have hb := pp.atom.bound
    rw [hr] at hb
    have he := pp.atom.earlier
    rw [hr] at he
    change some ((trace.placement n).position,(trace.placement n).tile) =
      some (pp.atom.position,pp.atom.tile) at hb
    simp only [Option.some.injEq,Prod.mk.injEq] at hb
    refine ⟨⟨.prior n he,?_⟩,?_⟩
    · change ThresholdRouteStep _ _ ((trace.placement n).position,(trace.placement n).tile) _
      rw [hb.1,hb.2]
      exact hthr
    · intro o ho
      simp only [OmegaSupportParent.occurrence?,Option.some.injEq] at ho
      rw [← ho]

end Support

/-! ## Construction -/

section Construct
variable {X : (simulator code hcode hseed).State}

/-- Finite source history. -/
def finiteKept {placements : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements X)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (keep : (SourceHistory.finite placements run).NonseedOccurrence → Prop)
    (closed : ParentClosed (SourceHistory.finite placements run) raw keep) :
    KeptHistory (SourceHistory.finite placements run) keep := by
  let S := simulator code hcode hseed
  let keepF : Finset (S.PlacementOccurrence placements) :=
    @Finset.filter _ (fun o : S.PlacementOccurrence placements => keep o)
      (Classical.decPred _) Finset.univ
  let edge := fun c => finite_edge (run := run) c (raw.parent c)
  let cert : S.PlacementDependencyCertificate run :=
    { support := ⟨fun c => Classical.choose (edge c)⟩
      SemanticPredecessor := fun _ _ => False
      semantic_before := fun h => h.elim }
  have hclosed : cert.SupportClosed keepF := by
    intro parent child hsup hchild
    have hspec := Classical.choose_spec (edge child) parent hsup
    simp only [keepF,Finset.mem_filter,Finset.mem_univ,true_and] at hchild ⊢
    exact closed child hchild parent hspec
  let sandwich := Classical.choice
    (run.exists_finiteCausalSandwich_of_supportClosed S cert keepF hclosed)
  have hkeep : keepNat placements keepF =
      KeepRank (SourceHistory.finite placements run) keep := by
    funext n
    apply propext
    constructor
    · rintro ⟨h,hm⟩
      simp only [keepF,Finset.mem_filter,Finset.mem_univ,true_and] at hm
      exact ⟨⟨n,h⟩,rfl,hm⟩
    · rintro ⟨x,rfl,hx⟩
      refine ⟨x.isLt,?_⟩
      simp only [keepF,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hx
  have hlen := length_retainedPlacements placements keepF
  rw [hkeep] at hlen
  have hcount : ∀ x : S.PlacementOccurrence placements, keep x →
      Nat.count (KeepRank (SourceHistory.finite placements run) keep) x.val <
        (S.retainedPlacements placements keepF).length := by
    intro x hx
    rw [hlen]
    exact Nat.count_strict_mono ⟨x,rfl,hx⟩ x.isLt
  have hsrc : ∀ y : Fin (S.retainedPlacements placements keepF).length,
      Nat.nth (KeepRank (SourceHistory.finite placements run) keep) y.val < placements.length ∧
        KeepRank (SourceHistory.finite placements run) keep
          (Nat.nth (KeepRank (SourceHistory.finite placements run) keep) y.val) := by
    intro y
    exact nth_spec_of_lt_count _ (lt_of_lt_of_eq y.isLt hlen)
  exact {
    state := sandwich.core
    hist := .finite (S.retainedPlacements placements keepF) sandwich.retainedRun
    occ := fun x hx => ⟨_,hcount x hx⟩
    occ_rank := fun x hx => rfl
    occ_placement := by
      intro x hx
      change (S.retainedPlacements placements keepF).get ⟨_,hcount x hx⟩ = placements.get x
      have hj : Nat.count (keepNat placements keepF) x.val <
          Nat.count (keepNat placements keepF) placements.length := by
        rw [hkeep]
        rw [← hlen]
        exact hcount x hx
      have e := getElem?_retainedPlacements placements keepF _ hj
      have hnth : Nat.nth (keepNat placements keepF)
          (Nat.count (keepNat placements keepF) x.val) = x.val := by
        rw [hkeep]
        exact Nat.nth_count ⟨x,rfl,hx⟩
      rw [hnth] at e
      rw [hkeep] at e
      rw [List.getElem?_eq_getElem (hcount x hx),List.getElem?_eq_getElem x.isLt] at e
      exact Option.some.inj e
    src := fun y => ⟨_,(hsrc y).1⟩
    src_keep := by
      intro y
      obtain ⟨x,hxr,hx⟩ := (hsrc y).2
      have : x = ⟨_,(hsrc y).1⟩ := Fin.ext hxr
      rw [← this]
      exact hx
    occ_src := by
      intro y
      apply Fin.ext
      change Nat.count _ (Nat.nth _ y.val) = y.val
      exact count_nth_of_lt_count _ (lt_of_lt_of_eq y.isLt hlen) }

/-- Omega source history (finitely many kept births give a finite history). -/
def omegaKept
    {source : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState}
    {trace : OmegaPlacementTrace (simulator code hcode hseed) source}
    {finish_eq : source.limitState (simulator code hcode hseed) = X}
    (raw : RawSkeleton (SourceHistory.omega source trace finish_eq))
    (keep : (SourceHistory.omega source trace finish_eq).NonseedOccurrence → Prop)
    (closed : ParentClosed (SourceHistory.omega source trace finish_eq) raw keep) :
    KeptHistory (SourceHistory.omega source trace finish_eq) keep := by
  let S := simulator code hcode hseed
  let keepN : ℕ → Prop := KeepRank (SourceHistory.omega source trace finish_eq) keep
  have hkN : ∀ n : ℕ, keepN n ↔ keep n := fun n =>
    ⟨fun ⟨x,hx,hk⟩ => hx ▸ hk,fun hk => ⟨n,rfl,hk⟩⟩
  let edge := fun c => omega_edge (finish_eq := finish_eq) c (raw.parent c)
  let cert : OmegaPlacementDependencyCertificate trace :=
    { physical := ⟨fun c => Classical.choose (edge c)⟩
      SemanticPredecessor := fun _ _ => False
      semantic_before := fun h => h.elim }
  have hclosed : cert.DownwardClosed keepN := by
    intro parent child hpred hchild
    rcases hpred with hsup | hsem
    · exact (hkN parent).mpr
        (closed child ((hkN child).mp hchild) parent (Classical.choose_spec (edge child) parent hsup))
    · exact hsem.elim
  by_cases hinf : (Set.ofPred keepN).Infinite
  · exact {
      state := (keptSequence trace cert keepN hclosed hinf).limitState S
      hist := .omega (keptSequence trace cert keepN hclosed hinf)
        (keptTrace trace cert keepN hclosed hinf) rfl
      occ := fun x _ => Nat.count keepN x
      occ_rank := fun x _ => rfl
      occ_placement := fun x hx => by
        change trace.placement (Nat.nth keepN (Nat.count keepN x)) = trace.placement x
        rw [Nat.nth_count ((hkN x).mpr hx)]
      src := fun y => Nat.nth keepN y
      src_keep := fun y => (hkN _).mp (Nat.nth_mem_of_infinite hinf y)
      occ_src := fun y => Nat.count_nth_of_infinite hinf y }
  · have hfin : (Set.ofPred keepN).Finite := Set.not_infinite.mp hinf
    let N := Classical.choose (finite_kept_bound keepN hfin)
    have hN : ∀ n, keepN n → n < N := Classical.choose_spec (finite_kept_bound keepN hfin)
    let L := (List.range (Nat.count keepN N)).map fun j => trace.placement (Nat.nth keepN j)
    have hL : L.length = Nat.count keepN N := by simp only [L,List.length_map,List.length_range]
    have hcount : ∀ x, keep x → Nat.count keepN x < L.length := by
      intro x hx
      rw [hL]
      exact Nat.count_strict_mono ((hkN x).mpr hx) (hN x ((hkN x).mpr hx))
    exact {
      state := prefixCore trace cert keepN hclosed N
      hist := .finite L (finiteRun trace cert keepN hclosed N)
      occ := fun x hx => ⟨Nat.count keepN x,hcount x hx⟩
      occ_rank := fun x hx => rfl
      occ_placement := fun x hx => by
        change L.get ⟨_,hcount x hx⟩ = trace.placement x
        simp only [L,List.get_eq_getElem,List.getElem_map,List.getElem_range]
        rw [Nat.nth_count ((hkN x).mpr hx)]
      src := fun y => Nat.nth keepN y.val
      src_keep := fun y => (hkN _).mp (nth_spec_of_lt_count keepN (lt_of_lt_of_eq y.isLt hL)).2
      occ_src := fun y => Fin.ext (count_nth_of_lt_count keepN (lt_of_lt_of_eq y.isLt hL)) }

/-- The kept sub-history of any source history. -/
def keptHistory (history : SourceHistory code hcode hseed X) (raw : RawSkeleton history)
    (keep : history.NonseedOccurrence → Prop) (closed : ParentClosed history raw keep) :
    KeptHistory history keep := by
  cases history with
  | finite placements run => exact finiteKept run raw keep closed
  | omega source trace finish_eq => exact omegaKept raw keep closed

end Construct

/-! ## Properties -/

theorem rank_injective' {X : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed X) {a b : history.NonseedOccurrence}
    (h : history.rank a = history.rank b) : a = b := by
  cases history with
  | finite placements run => exact Fin.ext h
  | omega source trace finish_eq => exact h

namespace KeptHistory
variable {X : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed X}
  {keep : history.NonseedOccurrence → Prop} (K : KeptHistory history keep)

theorem rank_lt {x y : history.NonseedOccurrence} (hx : keep x) (hy : keep y)
    (h : history.rank x < history.rank y) : K.hist.rank (K.occ x hx) < K.hist.rank (K.occ y hy) := by
  rw [K.occ_rank,K.occ_rank]
  exact Nat.count_strict_mono ⟨x,rfl,hx⟩ h

theorem rank_le {x y : history.NonseedOccurrence} (hx : keep x) (hy : keep y)
    (h : history.rank x ≤ history.rank y) : K.hist.rank (K.occ x hx) ≤ K.hist.rank (K.occ y hy) := by
  rw [K.occ_rank,K.occ_rank]
  exact Nat.count_monotone _ h

theorem src_occ {x : history.NonseedOccurrence} (hx : keep x) : K.src (K.occ x hx) = x := by
  have e := congrArg K.hist.rank (K.occ_src (K.occ x hx))
  rw [K.occ_rank,K.occ_rank] at e
  exact rank_injective' history
    (Nat.count_injective ⟨_,rfl,K.src_keep _⟩ ⟨x,rfl,hx⟩ e)

theorem occ_injective {x y : history.NonseedOccurrence} (hx : keep x) (hy : keep y)
    (h : K.occ x hx = K.occ y hy) : x = y := by
  rw [← K.src_occ hx,← K.src_occ hy,h]

theorem lookup_occ {x : history.NonseedOccurrence} (hx : keep x) :
    K.hist.lookup (K.hist.rank (K.occ x hx)) = history.lookup (history.rank x) := by
  rw [SourceHistory.lookup_rank,SourceHistory.lookup_rank,K.occ_placement]

theorem placement_src (y : K.hist.NonseedOccurrence) :
    history.placement (K.src y) = K.hist.placement y := by
  rw [← K.occ_placement (K.src y) (K.src_keep y),K.occ_src]

/-- A kept strictly earlier occurrence is placed in the kept finite past. -/
theorem mem_placementsBefore {x y : history.NonseedOccurrence} (hx : keep x) (hy : keep y)
    (h : history.rank y < history.rank x) :
    history.placement y ∈ K.hist.placementsBefore (K.occ x hx) := by
  rw [← K.occ_placement y hy]
  exact placement_mem_placementsBefore K.hist (K.rank_lt hy hx h)

/-- H is a subassembly of X. -/
theorem state_le : Configuration.IsSubconfiguration K.state.1 X.1 := by
  intro p t h
  rcases seed_or_occurrence K.hist h with hs | ⟨o,hpos,htile⟩
  · have hseed0 : ((simulator code hcode hseed).seedState).1 p = some t := by
      rw [seedState_raw]
      exact hs
    exact System.Produces.isSubconfiguration _ history.producible p t hseed0
  · have := SourceHistory.nodeAtFinal history (K.src o)
    rw [K.placement_src,hpos,htile] at this
    exact this

end KeptHistory

end

#print axioms Tile.Section4.Round3.R5StarKeptHistory.keptHistory
#print axioms Tile.Section4.Round3.R5StarKeptHistory.KeptHistory.mem_placementsBefore
#print axioms Tile.Section4.Round3.R5StarKeptHistory.KeptHistory.state_le

end Tile.Section4.Round3.R5StarKeptHistory
