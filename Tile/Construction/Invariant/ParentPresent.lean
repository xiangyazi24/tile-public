/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.Source

/-!
# Raw parents persist into every predecessor-closed substate

`docs/r5-m1m2-proof.md` §3.3 (claim-centre and late-pass cases) and an earlier draft FIRST-DECODE
§2: an old TAKE present before an event has its claim and its earlier stations present before
the same event.  The field `first_decode_legality` supplies an authenticated ancestry only
for some history of the AFTER state, which need not pass through the BEFORE state.  The
bridge is the static orientation certificate.

For one actual history of `finish` with its raw skeleton, and any valid orientation
certificate:

* `past_canAttach`, `past_sub`: the finite past of a birth enables that birth and is a
  substate of `finish`;
* `past_parent_present`: the chosen raw parent is already present in that finite past;
* `parent_direction`: the raw parent's direction is the predecessor direction of **every**
  certificate role of the child's tile.  A backwards-child contact would demand occupancy
  of the child's own cell in its finite past (`Valid.identified`, as in `Valid.new_matching`);
* `parent_present`: hence in **every** state `st` that is predecessor closed and a
  substate of `finish`, a present occurrence has its raw parent present;
* `ancestor_present`: by induction, every raw ancestor of a present occurrence is present;
* `ancestor_present_producible`: in particular in every producible substate of `finish`
  (`Valid.produces_occupied`), e.g. the BEFORE state of a one-step event into `finish`.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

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

/-- Every direction is one of the six enumerated faces. -/
theorem direction_surj (e : Direction 3) : ∃ k : Fin 6, Tile.Construction.Family.Seed.direction k =
    e := by
  obtain ⟨a, s⟩ := e
  fin_cases a <;> cases s
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- A stock tile with one glued face is in the certificate domain. -/
theorem mem_nonblankStock (t : TileType 3 (GluePort String))
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
        (e : Direction 3) (l : String)
    (he : t e = some l) : t ∈ nonblankStock := by
  unfold nonblankStock
  refine Finset.mem_filter.mpr ⟨ht, ?_⟩
  obtain ⟨k, hk⟩ := direction_surj e
  unfold nonblank
  refine List.any_eq_true.mpr ⟨k, List.mem_finRange k, ?_⟩
  rw [hk, he]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The finite past of a birth enables that very birth. -/
theorem past_canAttach (child : history.NonseedOccurrence) (past : history.FinitePast child) :
    (simulator code hcode hseed).CanAttach past.state (history.placement child).position
      (history.placement child).tile := by
  obtain ⟨state, prun⟩ := past
  cases history with
  | finite placements run =>
    change Fin placements.length at child
    obtain ⟨middle, h1, h2⟩ := run.splitAt (simulator code hcode hseed) child.val
      (Nat.le_of_lt child.isLt)
    have hst : state = middle := prun.final_unique (simulator code hcode hseed) h1
    subst hst
    rw [List.drop_eq_getElem_cons child.isLt] at h2
    cases h2 with
    | cons enabled _ => exact enabled
  | omega source trace finish_eq =>
    change Nat at child
    have hst : state = source.state child :=
      prun.final_unique (simulator code hcode hseed) (trace.prefixRun child)
    subst hst
    exact trace.enabled child

/-- The finite past of a birth is a substate of the final assembly. -/
theorem past_sub (child : history.NonseedOccurrence) (past : history.FinitePast child) :
    Configuration.IsSubconfiguration past.state.1 finish.1 := by
  obtain ⟨state, prun⟩ := past
  cases history with
  | finite placements run =>
    change Fin placements.length at child
    obtain ⟨middle, h1, h2⟩ := run.splitAt (simulator code hcode hseed) child.val
      (Nat.le_of_lt child.isLt)
    have hst : state = middle := prun.final_unique (simulator code hcode hseed) h1
    subst hst
    exact h2.isSubconfiguration (simulator code hcode hseed)
  | omega source trace finish_eq =>
    change Nat at child
    have hst : state = source.state child :=
      prun.final_unique (simulator code hcode hseed) (trace.prefixRun child)
    subst hst
    intro p t h
    have := source.stage_le_limitRaw (simulator code hcode hseed) child p t h
    rw [← finish_eq]
    simpa only [System.OmegaSequence.limitState_val] using this

/-- **The chosen raw parent is present in the finite past of the child.** -/
theorem past_parent_present (raw : RawSkeleton history) (child : history.NonseedOccurrence)
    (past : history.FinitePast child) :
    past.state.1 (raw.parent child).atom.position = some (raw.parent child).atom.tile := by
  have hbound := (raw.parent child).atom.bound
  have hearlier := (raw.parent child).atom.earlier
  generalize (raw.parent child).atom.ref = ref at hbound hearlier
  generalize (raw.parent child).atom.position = position at hbound ⊢
  generalize (raw.parent child).atom.tile = tile at hbound ⊢
  obtain ⟨state, prun⟩ := past
  change state.1 position = some tile
  cases ref with
  | seed q =>
    obtain ⟨rfl, hq⟩ := hbound
    exact prun.isSubconfiguration (simulator code hcode hseed) q tile hq
  | birth n =>
    change history.lookup n = some (position, tile) at hbound
    change n < history.rank child at hearlier
    cases history with
    | finite placements run =>
      change Fin placements.length at child
      change placements[n]?.map (fun pl => (pl.position, pl.tile)) = some (position, tile)
        at hbound
      change n < child.val at hearlier
      obtain ⟨pl, hpl, hpt⟩ := Option.map_eq_some_iff.mp hbound
      have h' : (placements.take child.val)[n]? = some pl := by
        rw [List.getElem?_take_of_lt hearlier]; exact hpl
      have hmem : pl ∈ placements.take child.val := List.mem_of_getElem? h'
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      simp only [Prod.mk.injEq] at hpt
      rw [← hpt.1, ← hpt.2]
      exact this
    | omega source trace finish_eq =>
      change Nat at child
      change some ((trace.placement n).position, (trace.placement n).tile) = some (position, tile)
        at hbound
      change n < child at hearlier
      simp only [Option.some.injEq, Prod.mk.injEq] at hbound
      have hmem : trace.placement n ∈ trace.prefixPlacements child := by
        unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
        exact List.mem_ofFn.mpr ⟨⟨n, hearlier⟩, rfl⟩
      have := prun.final_value_of_mem (simulator code hcode hseed) hmem
      rw [← hbound.1, ← hbound.2]
      exact this

variable (htemp : code.temperature = 1)
include htemp

/-- **The raw parent lies across the predecessor face of every certificate role of the
child's tile.** -/
theorem parent_direction {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (child : history.NonseedOccurrence) (r : Role certificate)
    (hr : tileOf r = (history.placement child).tile) :
    (raw.parent child).direction = pred r := by
  obtain ⟨past⟩ := history.finitePast_nonempty child
  have closed := valid.finite_occupied code hcode htemp hseed
    (past.run.toFiniteProduces (simulator code hcode hseed))
  have hval := past_parent_present raw child past
  have hstock : (raw.parent child).atom.tile ∈ (simulator code hcode hseed).tileSet :=
    past.state.property.1 _ _ hval
  have hpos : 0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
      (tileOf r) (raw.parent child).atom.tile (raw.parent child).direction := by
    rw [hr]; exact (raw.parent child).positive
  rcases valid.identified code hcode hseed r _ _ hstock hpos with
    ⟨hpred, _⟩ | ⟨c', htile, hchild⟩
  · exact hpred
  · exfalso
    have hvalue : past.state.1 (raw.parent child).atom.position = some (tileOf c') := by
      rw [← htile]; exact hval
    have hback := closed _ c' hvalue
    have hadj : (raw.parent child).atom.position =
        nbr (history.placement child).position (raw.parent child).direction :=
      (raw.parent child).adjacent.symm
    change past.state.1 (nbr (raw.parent child).atom.position (pred c')) ≠ none at hback
    rw [← hchild, hadj, nbr_nbr_opposite] at hback
    exact hback (past_canAttach child past).2.1

/-- **A present occurrence has its raw parent present**, in every predecessor-closed
substate of the final assembly. -/
theorem parent_present {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hclosed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) st.1)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    (child : history.NonseedOccurrence)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (raw.parent child).atom.position = some (raw.parent child).atom.tile := by
  have hstock := history.placement_mem child
  obtain ⟨l, hl, -, -⟩ := (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue
      ((history.placement child).tile (raw.parent child).direction)
      ((raw.parent child).atom.tile (raw.parent child).direction.opposite)).mp (by
    have h := (raw.parent child).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue] at h
    exact h)
  have hmem := mem_nonblankStock _ hstock _ l hl
  obtain ⟨δ, hδ⟩ := valid.coverage ⟨_, hmem⟩
  let r : Role certificate := ⟨⟨_, hmem⟩, ⟨δ, hδ⟩⟩
  have hdir := parent_direction htemp valid raw child r rfl
  have h := hclosed _ r hchild
  change st.1 (nbr (history.placement child).position (pred r)) ≠ none at h
  rw [← hdir] at h
  have hadj : nbr (history.placement child).position (raw.parent child).direction =
      (raw.parent child).atom.position := (raw.parent child).adjacent
  rw [hadj] at h
  obtain ⟨past⟩ := history.finitePast_nonempty child
  have hfin := past_sub child past _ _ (past_parent_present raw child past)
  cases hst : st.1 (raw.parent child).atom.position with
  | none => exact absurd hst h
  | some t =>
    have := hsub _ _ hst
    rw [hfin] at this
    rw [Option.some.inj this]

omit htemp in
/-- The parent relation of the raw skeleton, as a relation on occurrences. -/
def ParentOf (raw : RawSkeleton history) (parent child : history.NonseedOccurrence) : Prop :=
  (raw.parent child).atom.ref = .birth (history.rank parent)

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

/-- **Every raw ancestor of a present occurrence is present**, in every
predecessor-closed substate of the final assembly. -/
theorem ancestor_present {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hclosed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) st.1)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    {ancestor child : history.NonseedOccurrence}
    (hanc : Relation.ReflTransGen (ParentOf raw) ancestor child)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (history.placement ancestor).position = some (history.placement ancestor).tile := by
  induction hanc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hchild
  | head hpc _ ih =>
    have h := parent_present htemp valid raw st hclosed hsub _ ih
    obtain ⟨hp, ht⟩ := parentOf_node raw hpc
    rw [hp, ht] at h
    exact h

/-- **In every producible substate of the final assembly**, e.g. the BEFORE state of a
one-step event into it, every raw ancestor of a present occurrence is present. -/
theorem ancestor_present_producible {certificate : Certificate} (valid : Valid certificate)
    (raw : RawSkeleton history) (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    {ancestor child : history.NonseedOccurrence}
    (hanc : Relation.ReflTransGen (ParentOf raw) ancestor child)
    (hchild : st.1 (history.placement child).position = some (history.placement child).tile) :
    st.1 (history.placement ancestor).position = some (history.placement ancestor).tile :=
  ancestor_present htemp valid raw st (valid.produces_occupied code hcode htemp hseed hst) hsub
    hanc hchild

end

#print axioms direction_surj
#print axioms mem_nonblankStock
#print axioms past_canAttach
#print axioms past_sub
#print axioms past_parent_present
#print axioms parent_direction
#print axioms parent_present
#print axioms parentOf_node
#print axioms ancestor_present
#print axioms ancestor_present_producible

end Tile.Construction.Invariant.ParentPresent
