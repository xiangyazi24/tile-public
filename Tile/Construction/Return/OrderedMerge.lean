/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.RecordsOnOrderedHistory

/-! The ordered merge of an actual seed history with a relative production
(the source analysis §4, `orderedMergeHistory`): one finite or strict omega seed history of
the exact endpoint in which every old event occurs with its own placement and
the old chronological order is kept.

* finite relative production: each relative event is appended (finite old
  history, `stepFinite`) or inserted after a finite old prefix at which it is
  already enabled (omega old history, `stepOmega`; the tail is the existing
  `patchedRun`, whose limit is the old limit plus the new cell);
* finite old history, omega relative production: the old placements are
  prepended to the relative trace (`prependTrace`);
* omega old and omega relative: the existing productive dovetail scheduler
  `OmegaDovetail.run` (`Tile/ATAM/Transitivity.lean`); its trace is the
  canonical trace of that run, and the old event `i` is the step at which the
  left cursor advances from `i` to `i+1` (`dovetail_left_step`).
The lookup embedding is then read off the occurrence map (`embedding_of_ext`).
No ordinal sum, no `Produces.trans` shortcut. -/
set_option autoImplicit false
namespace Tile.Construction.Return.OrderedMerge
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.System Tile.ATAM.System.OmegaCausalProjection
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Classical
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## Order-preserving occurrence maps -/

/-- Every old occurrence occurs in `J` with its own placement, in the old order. -/
def OrderedExt {G X : (simulator code hcode hseed).State} (H : SourceHistory code hcode hseed G)
    (J : SourceHistory code hcode hseed X) : Prop :=
  ∃ io : H.NonseedOccurrence → J.NonseedOccurrence,
    (∀ o, J.placement (io o) = H.placement o) ∧
    ∀ a b, H.rank a < H.rank b → J.rank (io a) < J.rank (io b)

theorem OrderedExt.refl {G : (simulator code hcode hseed).State}
    (H : SourceHistory code hcode hseed G) : OrderedExt H H :=
  ⟨id,fun _ => rfl,fun _ _ h => h⟩

theorem OrderedExt.trans {G Y X : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed G} {K : SourceHistory code hcode hseed Y}
    {J : SourceHistory code hcode hseed X} (h1 : OrderedExt H K) (h2 : OrderedExt K J) :
    OrderedExt H J := by
  obtain ⟨i1,n1,o1⟩ := h1
  obtain ⟨i2,n2,o2⟩ := h2
  exact ⟨i2 ∘ i1,fun o => (n2 (i1 o)).trans (n1 o),fun a b h => o2 _ _ (o1 a b h)⟩

/-- The lookup embedding of an order-preserving occurrence map. -/
theorem embedding_of_ext {G X : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed G} {J : SourceHistory code hcode hseed X}
    (hext : OrderedExt H J) :
    ∃ h : H.Embedding J, ∃ io : H.NonseedOccurrence → J.NonseedOccurrence,
      (∀ o, J.rank (io o) = h.rankMap (H.rank o)) ∧
      (∀ o, J.placement (io o) = H.placement o) ∧
      (∀ a b, H.rank a < H.rank b → J.rank (io a) < J.rank (io b)) := by
  obtain ⟨io,hnode,horder⟩ := hext
  let f : ℕ → ℕ := fun n =>
    if hn : ∃ o : H.NonseedOccurrence, H.rank o = n then J.rank (io (choose hn)) else 0
  have hf : ∀ o, f (H.rank o) = J.rank (io o) := by
    intro o
    have hn : ∃ o' : H.NonseedOccurrence, H.rank o' = H.rank o := ⟨o,rfl⟩
    change (if hn : ∃ o' : H.NonseedOccurrence, H.rank o' = H.rank o then
      J.rank (io (choose hn)) else 0) = _
    rw [dif_pos hn,Tile.Construction.Tower.KeptHistory.rank_injective' H (choose_spec hn)]
  refine ⟨⟨f,?_⟩,io,fun o => (hf o).symm,hnode,horder⟩
  intro n position tile hl
  obtain ⟨o,ho,hpos,htile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some H hl
  rw [← ho,hf o,SourceHistory.lookup_rank,hnode o,hpos,htile]

/-! ## One relative event after a finite or omega old history -/

/-- An old finite index read inside the appended list. -/
def liftFin {α : Type*} (l : List α) (a : α) (i : Fin l.length) : Fin (l ++ [a]).length :=
  ⟨i.val,by rw [List.length_append,List.length_singleton]; exact Nat.lt_succ_of_lt i.isLt⟩

theorem stepFinite {G : (simulator code hcode hseed).State}
    {ps : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState ps G)
    (pl : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach G pl.position pl.tile) :
    OrderedExt (SourceHistory.finite ps run)
      (SourceHistory.finite (ps ++ [pl])
        (System.PlacementRun.snoc (simulator code hcode hseed) run (placement := pl) en rfl)) := by
  refine ⟨fun o => liftFin ps pl o,?_,?_⟩
  · intro o
    change Fin ps.length at o
    change (ps ++ [pl]).get (liftFin ps pl o) = ps.get o
    simp only [List.get_eq_getElem]
    exact List.getElem_append_left o.isLt
  · intro a b h
    exact h

/-- The relative trace of a run prepended by a finite run. -/
theorem prependTrace : ∀ {start mid : (simulator code hcode hseed).State}
    {ps : List (simulator code hcode hseed).Placement},
    (simulator code hcode hseed).PlacementRun start ps mid →
    ∀ (R : (simulator code hcode hseed).OmegaSequence mid)
      (TR : OmegaPlacementTrace (simulator code hcode hseed) R),
    ∃ (R' : (simulator code hcode hseed).OmegaSequence start)
      (TR' : OmegaPlacementTrace (simulator code hcode hseed) R'),
      R'.limitState (simulator code hcode hseed) = R.limitState (simulator code hcode hseed) ∧
      (∀ k (hk : k < ps.length), TR'.placement k = ps[k]) ∧
      ∀ k, TR'.placement (ps.length + k) = TR.placement k := by
  intro start mid ps run
  induction run with
  | nil state =>
    intro R TR
    refine ⟨R,TR,rfl,fun k hk => absurd hk (Nat.not_lt_zero _),fun k => ?_⟩
    simp only [List.length_nil,Nat.zero_add]
  | @cons before finish pl rest en tail ih =>
    intro R TR
    obtain ⟨R1,TR1,hlim,hpre,hpost⟩ := ih R TR
    let R' := R1.consStep (simulator code hcode hseed)
      ((simulator code hcode hseed).canAttach_oneStep before pl.position pl.tile en)
    let TR' : OmegaPlacementTrace (simulator code hcode hseed) R' := {
      placement := fun n => match n with
        | 0 => pl
        | n+1 => TR1.placement n
      enabled := fun n => match n with
        | 0 => en
        | n+1 => TR1.enabled n
      state_succ := fun n => match n with
        | 0 => R1.start
        | n+1 => TR1.state_succ n }
    refine ⟨R',TR',?_,?_,?_⟩
    · exact (R1.consStep_limitState (simulator code hcode hseed) _).trans hlim
    · intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        have hk' : k < rest.length := by simpa using hk
        exact hpre k hk'
    · intro k
      have e : (pl :: rest).length + k = (rest.length + k) + 1 := by
        simp only [List.length_cons]; omega
      rw [e]
      exact hpost k

/-- The index of an old omega event after one event is inserted at time `N`. -/
def shiftAt (N i : ℕ) : ℕ := if i < N then i else i+1

/-- One relative event after an omega old history: insert it after a finite
old prefix at which it is enabled. -/
theorem stepOmega0
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    (pl : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach (L.limitState (simulator code hcode hseed))
      pl.position pl.tile) :
    ∃ J : SourceHistory code hcode hseed
        ((simulator code hcode hseed).attachState (L.limitState (simulator code hcode hseed))
          pl.position pl.tile en),
      OrderedExt (SourceHistory.omega L TL rfl) J := by
  obtain ⟨N,henabled⟩ := L.canAttach_eventually_of_limit (simulator code hcode hseed) en
  let P := L.patchedRun (simulator code hcode hseed) pl.position pl.tile en.2.1 N henabled
  have hne : ∀ k, (TL.placement (N+k)).position ≠ pl.position := by
    intro k heq
    have hval : (L.state (N+k+1)).1 (TL.placement (N+k)).position =
        some (TL.placement (N+k)).tile := by
      rw [TL.state_succ,System.attachState_val]
      exact Configuration.place_same _ _ _
    have hlim := L.stage_le_limitRaw (simulator code hcode hseed) (N+k+1) _ _ hval
    have hv : L.limitRaw (simulator code hcode hseed) pl.position = none := en.2.1
    rw [heq,hv] at hlim
    cases hlim
  have hsub : ∀ k, Configuration.IsSubconfiguration (L.state (N+k)).1
      (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled k).1 := by
    intro k
    rw [OmegaSequence.patchedState_val]
    exact Configuration.isSubconfiguration_place (henabled (N+k) (Nat.le_add_right N k)).2.1
  have hen : ∀ k, (simulator code hcode hseed).CanAttach
      (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled k)
      (TL.placement (N+k)).position (TL.placement (N+k)).tile := by
    intro k
    apply (TL.enabled (N+k)).mono (simulator code hcode hseed) (hsub k)
    unfold Configuration.Vacant
    rw [OmegaSequence.patchedState_val,Configuration.place_of_ne _ _ (hne k)]
    exact (TL.enabled (N+k)).2.1
  let TP : OmegaPlacementTrace (simulator code hcode hseed) P := {
    placement := fun k => TL.placement (N+k)
    enabled := hen
    state_succ := fun k => by
      apply Subtype.ext
      change (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled (k+1)).1 =
        ((simulator code hcode hseed).attachState
          (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled k)
          (TL.placement (N+k)).position (TL.placement (N+k)).tile (hen k)).1
      rw [System.attachState_val,OmegaSequence.patchedState_val,OmegaSequence.patchedState_val]
      have h1 : (L.state (N+(k+1))).1 =
          (L.state (N+k)).1.place (TL.placement (N+k)).position (TL.placement (N+k)).tile := by
        rw [← Nat.add_assoc,TL.state_succ,System.attachState_val]
      rw [h1]
      exact Configuration.place_comm_of_ne _ _ _ (hne k) }
  have hrun : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      (TL.prefixPlacements N ++ [pl])
      (L.patchedState (simulator code hcode hseed) pl.position pl.tile N henabled 0) :=
    (TL.prefixRun N).snoc (simulator code hcode hseed) (placement := pl) (henabled N (le_refl N))
        rfl
  obtain ⟨R',TR',hlim,hpre,hpost⟩ := prependTrace hrun P TP
  have hlim' : R'.limitState (simulator code hcode hseed) =
      (simulator code hcode hseed).attachState (L.limitState (simulator code hcode hseed))
        pl.position pl.tile en :=
    hlim.trans (L.patchedRun_limitState (simulator code hcode hseed) pl.position pl.tile en N
        henabled)
  have hlen : (TL.prefixPlacements N ++ [pl]).length = N+1 := by simp
  refine ⟨SourceHistory.omega R' TR' hlim',fun i => shiftAt N i,?_,?_⟩
  · intro i
    change ℕ at i
    change TR'.placement (shiftAt N i) = TL.placement i
    by_cases hi : i < N
    · rw [shiftAt,if_pos hi,hpre i (by rw [hlen]; omega),
        List.getElem_append_left (by simpa using hi)]
      simp [OmegaPlacementTrace.prefixPlacements]
    · rw [shiftAt,if_neg hi]
      have e : i + 1 = (TL.prefixPlacements N ++ [pl]).length + (i - N) := by
        rw [hlen]; omega
      rw [e,hpost]
      change TL.placement (N + (i - N)) = TL.placement i
      congr 1
      omega
  · intro a b h
    change ℕ at a b
    change a < b at h
    change shiftAt N a < shiftAt N b
    unfold shiftAt
    split_ifs <;> omega

theorem stepOmega {G : (simulator code hcode hseed).State}
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    (hfin : L.limitState (simulator code hcode hseed) = G)
    (pl : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach G pl.position pl.tile) :
    ∃ J : SourceHistory code hcode hseed
        ((simulator code hcode hseed).attachState G pl.position pl.tile en),
      OrderedExt (SourceHistory.omega L TL hfin) J := by
  subst hfin
  exact stepOmega0 L TL pl en

/-- A finite relative production after any old history. -/
theorem finiteRel : ∀ {G X : (simulator code hcode hseed).State}
    {qs : List (simulator code hcode hseed).Placement},
    (simulator code hcode hseed).PlacementRun G qs X →
    ∀ H : SourceHistory code hcode hseed G, ∃ J : SourceHistory code hcode hseed X,
        OrderedExt H J := by
  intro G X qs relRun
  induction relRun with
  | nil state => intro H; exact ⟨H,OrderedExt.refl H⟩
  | @cons before finish pl rest en tail ih =>
    intro H
    have step : ∃ K : SourceHistory code hcode hseed
        ((simulator code hcode hseed).attachState before pl.position pl.tile en),
            OrderedExt H K := by
      cases H with
      | finite ps run => exact ⟨_,stepFinite run pl en⟩
      | omega L TL hfin => exact stepOmega L TL hfin pl en
    obtain ⟨K,hK⟩ := step
    obtain ⟨J,hJ⟩ := ih K
    exact ⟨J,hK.trans hJ⟩

/-- A finite old history followed by an omega relative production. -/
theorem finiteOmega {G X : (simulator code hcode hseed).State}
    {ps : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState ps G)
    (R : (simulator code hcode hseed).OmegaSequence G)
    (hR : R.limitState (simulator code hcode hseed) = X) :
    ∃ J : SourceHistory code hcode hseed X, OrderedExt (SourceHistory.finite ps run) J := by
  obtain ⟨R',TR',hlim,hpre,_⟩ := prependTrace run R (OmegaPlacementTrace.ofOmega R)
  refine ⟨SourceHistory.omega R' TR' (hlim.trans hR),fun o => (show Fin ps.length from o).val,?_,?_⟩
  · intro o
    change Fin ps.length at o
    change TR'.placement o.val = ps.get o
    rw [hpre _ o.isLt,List.get_eq_getElem]
  · intro a b h
    exact h

/-! ## Omega old history and omega relative production: the dovetail -/

/-- Two placements into one configuration, the second at a vacant cell, with
the same result agree. -/
theorem place_eq_place {ι α : Type*} [DecidableEq ι] {A : Configuration ι α} {p q : ι}
    {s t : α} (hq : A q = none) (h : A.place p s = A.place q t) : p = q ∧ s = t := by
  have hpq : p = q := by
    by_contra hne
    have hq' := congrFun h q
    rw [Configuration.place_of_ne _ _ (Ne.symm hne),Configuration.place_same,hq] at hq'
    cases hq'
  subst hpq
  have hp := congrFun h p
  simp only [Configuration.place_same,Option.some.injEq] at hp
  exact ⟨rfl,hp⟩

section Dovetail
variable (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
  (R : (simulator code hcode hseed).OmegaSequence (L.limitState (simulator code hcode hseed)))

/-- For every old index the left cursor advances from it at some step. -/
theorem dovetail_left_step (i : ℕ) : ∃ n,
    (OmegaDovetail.cursor (simulator code hcode hseed) L R n).leftIndex = i ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).leftIndex = i+1 ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).rightIndex =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R n).rightIndex := by
  have hex := OmegaDovetail.leftIndex_cofinal (simulator code hcode hseed) L R (i+1)
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have h0 := Nat.find_spec hex
    rw [h,OmegaDovetail.cursor_zero] at h0
    exact Nat.not_succ_le_zero i h0
  obtain ⟨n,hn⟩ : ∃ n, Nat.find hex = n+1 := Nat.exists_eq_succ_of_ne_zero hpos
  have hn0 : i+1 ≤ (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).leftIndex := by
    rw [← hn]; exact Nat.find_spec hex
  have hmin : ¬ i+1 ≤ (OmegaDovetail.cursor (simulator code hcode hseed) L R n).leftIndex :=
    Nat.find_min hex (by omega)
  refine ⟨n,?_⟩
  rcases OmegaDovetail.cursor_index_cases (simulator code hcode hseed) L R n with h | h
  · rw [h.1] at hn0
    exact ⟨by omega,by rw [h.1]; omega,h.2⟩
  · rw [h.1] at hn0
    exact absurd hn0 hmin

/-- The step at which old event `i` is performed. -/
def leftTime (i : ℕ) : ℕ := choose (dovetail_left_step L R i)

theorem leftTime_spec (i : ℕ) :
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i)).leftIndex = i ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i + 1)).leftIndex = i+1 ∧
    (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i + 1)).rightIndex =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R (leftTime L R i)).rightIndex :=
  choose_spec (dovetail_left_step L R i)

theorem leftTime_strict {i j : ℕ} (h : i < j) : leftTime L R i < leftTime L R j := by
  by_contra hle
  have hle' : leftTime L R j ≤ leftTime L R i := Nat.le_of_not_lt hle
  have hm := OmegaDovetail.leftIndex_mono (simulator code hcode hseed) L R hle'
  simp only at hm
  rw [(leftTime_spec L R i).1,(leftTime_spec L R j).1] at hm
  omega

/-- The dovetail step at which the left cursor advances performs exactly the
old event. -/
theorem dovetail_node (TL : OmegaPlacementTrace (simulator code hcode hseed) L) (n i : ℕ)
    (h1 : (OmegaDovetail.cursor (simulator code hcode hseed) L R n).leftIndex = i)
    (h2 : (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).leftIndex = i+1)
    (h3 : (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).rightIndex =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R n).rightIndex) :
    (OmegaPlacementTrace.ofOmega (OmegaDovetail.run (simulator code hcode hseed) L R)).placement n =
      TL.placement i := by
  have e1 := (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).raw_eq
  have e0 := (OmegaDovetail.cursor (simulator code hcode hseed) L R n).raw_eq
  rw [h2,h3] at e1
  rw [h1] at e0
  have hL : (L.state (i+1)).1 = (L.state i).1.place (TL.placement i).position
      (TL.placement i).tile := by
    rw [TL.state_succ,System.attachState_val]
  have hbase : L.limitRaw (simulator code hcode hseed) (TL.placement i).position ≠ none := by
    have hb := L.stage_le_limitRaw (simulator code hcode hseed) (i+1) (TL.placement i).position
      (TL.placement i).tile (by rw [hL]; exact Configuration.place_same _ _ _)
    rw [hb]
    exact Option.some_ne_none _
  rw [hL,Configuration.baseOverlay_place_approx _ _ _ _ hbase,← e0] at e1
  let TD := OmegaPlacementTrace.ofOmega (OmegaDovetail.run (simulator code hcode hseed) L R)
  have hD : (OmegaDovetail.cursor (simulator code hcode hseed) L R (n+1)).state.1 =
      (OmegaDovetail.cursor (simulator code hcode hseed) L R n).state.1.place
        (TD.placement n).position (TD.placement n).tile := by
    have hs := congrArg Subtype.val (TD.state_succ n)
    rw [System.attachState_val] at hs
    exact hs
  have hvac : (OmegaDovetail.cursor (simulator code hcode hseed) L R n).state.1
      (TD.placement n).position = none := (TD.enabled n).2.1
  obtain ⟨hp,ht⟩ := place_eq_place hvac (e1.symm.trans hD)
  exact System.Placement.ext hp.symm ht.symm

end Dovetail

theorem omegaOmega
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    {X : (simulator code hcode hseed).State}
    (R : (simulator code hcode hseed).OmegaSequence (L.limitState (simulator code hcode hseed)))
    (hR : R.limitState (simulator code hcode hseed) = X) :
    ∃ J : SourceHistory code hcode hseed X, OrderedExt (SourceHistory.omega L TL rfl) J := by
  refine ⟨SourceHistory.omega (OmegaDovetail.run (simulator code hcode hseed) L R)
      (OmegaPlacementTrace.ofOmega (OmegaDovetail.run (simulator code hcode hseed) L R))
      ((OmegaDovetail.run_limitState (simulator code hcode hseed) L R).trans hR),
    fun i => leftTime L R i,?_,?_⟩
  · intro i
    change ℕ at i
    obtain ⟨h1,h2,h3⟩ := leftTime_spec L R i
    exact dovetail_node L R TL _ i h1 h2 h3
  · intro a b h
    exact leftTime_strict L R h

theorem omegaOmega' {G X : (simulator code hcode hseed).State}
    (L : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState)
    (TL : OmegaPlacementTrace (simulator code hcode hseed) L)
    (hfin : L.limitState (simulator code hcode hseed) = G)
    (R : (simulator code hcode hseed).OmegaSequence G)
    (hR : R.limitState (simulator code hcode hseed) = X) :
    ∃ J : SourceHistory code hcode hseed X, OrderedExt (SourceHistory.omega L TL hfin) J := by
  subst hfin
  exact omegaOmega L TL R hR

/-! ## The ordered merge -/

/-- the source analysis §4.4, `orderedMergeHistory`: an actual seed history of the endpoint
of any relative production, retaining every old event, its placement and the
old order, with the lookup embedding of the old history. -/
theorem orderedMergeHistory {G X : (simulator code hcode hseed).State}
    (H : SourceHistory code hcode hseed G)
    (relative : (simulator code hcode hseed).Produces G X) :
    ∃ J : SourceHistory code hcode hseed X,
    ∃ h : H.Embedding J,
    ∃ io : H.NonseedOccurrence → J.NonseedOccurrence,
      (∀ o, J.rank (io o) = h.rankMap (H.rank o)) ∧
      (∀ o, J.placement (io o) = H.placement o) ∧
      (∀ a b, H.rank a < H.rank b → J.rank (io a) < J.rank (io b)) := by
  have hext : ∃ J : SourceHistory code hcode hseed X, OrderedExt H J := by
    rcases relative with hfin | ⟨R,hR⟩
    · obtain ⟨qs,relRun⟩ := System.PlacementRun.exists_of_finiteProduces
        (simulator code hcode hseed) hfin
      exact finiteRel relRun H
    · cases H with
      | finite ps run => exact finiteOmega run R hR
      | omega L TL hfin => exact omegaOmega' L TL hfin R hR
  obtain ⟨J,hJ⟩ := hext
  exact ⟨J,embedding_of_ext hJ⟩

end

#print axioms embedding_of_ext
#print axioms prependTrace
#print axioms stepOmega
#print axioms finiteRel
#print axioms finiteOmega
#print axioms omegaOmega
#print axioms orderedMergeHistory

end Tile.Construction.Return.OrderedMerge
