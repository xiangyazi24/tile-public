/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Labels.SenderOutputs
import Tile.Construction.Invariant.CleanRoot
import Tile.Construction.Tower.PullbackAncestry

/-!
# Tower ancestry: a tower of height `n` is a complete ancestry of the prefix history

`docs/r5-transport-proof.md` §4.1 ("Two settings") and review the source analysis §1 item 1: the
setting-A sender induction `Tile.Construction.Transport.SenderPrime.inv_all` and every
complete-ancestry lemma take an `AuthenticatedAncestry raw`, while inside the local step only a
corrected `Tower raw n` (registrations with `LocalData` of every occurrence of rank `< n`) is
available.  Instead of re-proving the TowerLocal forms one by one, this module shows that the two
settings coincide:

* the occurrences of rank `< n` are closed under raw parents, so
  `Tile.Construction.Tower.KeptHistory.keptHistory` gives the actual prefix history `(K raw n).hist`
  of exactly those occurrences, in order; since they form an initial segment of the ranks, the kept
  rank map is the identity (`rank_occ`, `rank_src`), lookups agree (`hlook`) and the strict order is
  preserved trivially;
* the tower's registrations, raw parents, prior SELECT root bindings, `EdgeData` and parent
  decorations transport to the prefix history by the checked rank-map transports
  (`registration_reindex`, `atom_reindex`, `decoration_reindex`) at the identity map, and the
  identity reindexing changes no record (`authSource_reindex_id`), so the prefix ancestry
  `ancT T` has **literally the tower's sources** (`ancT_source`), the same ranks and placements;
* a `DecoratedCommit` on the prefix history returns to the original history at the same
  occurrence by `commit_reindex` at the identity map (`commitBack`).

Hence every setting-A output is a setting-B output.  First consumer: **`senderCommitB`**, the
step item `Tile.Construction.Tower.BirthStep.SenderCommitB` (review the source analysis §3, output
(i) of the joint sender induction on the corrected tower), from
`Tile.Construction.Labels.SenderOutputs.senderCommit_outgoing` with the unconditional chain facts
`Tile.Construction.Invariant.CleanRoot.chainFacts`.
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.Ancestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex
open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex
open Tile.Construction.Tower.BirthChain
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
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

/-! ## 1. Counting an initial segment -/

/-- `Nat.count p m = m` when `p` holds below `m`. -/
theorem count_eq_self (p : ℕ → Prop) [DecidablePred p] (m : ℕ) (h : ∀ k, k < m → p k) :
    Nat.count p m = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.count_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      if_pos (h m (Nat.lt_succ_self m))]

/-! ## 2. The prefix history of a tower height -/

section Prefix
variable (raw : RawSkeleton history) (n : ℕ)

/-- The occurrences below the tower height. -/
abbrev keep (x : history.NonseedOccurrence) : Prop := history.rank x < n

/-- Raw parents of occurrences below `n` are below `n`. -/
theorem parentClosed : ParentClosed history raw (keep n) := by
  intro child hc parent hp
  have he := (raw.parent child).atom.earlier
  rw [hp] at he
  exact lt_trans (show history.rank parent < history.rank child from he) hc

/-- The actual history of the occurrences of rank `< n`, in order. -/
def K : KeptHistory history (keep n) := keptHistory history raw (keep n) (parentClosed raw n)

theorem keepRank_of_lt {x : history.NonseedOccurrence} {m : ℕ} (hm : m < history.rank x)
    (hx : keep n x) : KeepRank history (keep n) m := by
  obtain ⟨z, hz⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt history hm
  exact ⟨z, hz, by change history.rank z < n; rw [hz]; exact lt_trans hm hx⟩

/-- The kept rank map is the identity: the kept ranks form an initial segment. -/
theorem rank_occ {x : history.NonseedOccurrence} (hx : keep n x) :
    (K raw n).hist.rank ((K raw n).occ x hx) = history.rank x := by
  rw [(K raw n).occ_rank]
  exact count_eq_self _ _ (fun k hk => keepRank_of_lt n hk hx)

theorem rank_src (y : (K raw n).hist.NonseedOccurrence) :
    (K raw n).hist.rank y = history.rank ((K raw n).src y) := by
  conv_lhs => rw [← (K raw n).occ_src y]
  exact rank_occ raw n ((K raw n).src_keep y)

/-- Lookups agree on the kept ranks (rank map `id`). -/
theorem hlook : ∀ m, KeepRank history (keep n) m →
    (K raw n).hist.lookup (id m) = history.lookup m := by
  rintro m ⟨x, rfl, hx⟩
  have e := (K raw n).lookup_occ hx
  rw [rank_occ raw n hx] at e
  exact e

theorem hlt : ∀ a b, KeepRank history (keep n) a → KeepRank history (keep n) b → a < b →
    id a < id b := fun _ _ _ _ h => h

theorem good_src (y : (K raw n).hist.NonseedOccurrence) :
    KeepRank history (keep n) (history.rank ((K raw n).src y)) :=
  ⟨_, rfl, (K raw n).src_keep y⟩

theorem hy (y : (K raw n).hist.NonseedOccurrence) :
    (K raw n).hist.rank y = id (history.rank ((K raw n).src y)) := rank_src raw n y

/-! ### Goodness of the references of a record below `n` -/

theorem good_of_le {c : history.NonseedOccurrence} (hc : keep n c) {ref : EntryRef}
    (hE : history.Earlier ref c ∨ ref = .birth (history.rank c)) :
    RefGood (KeepRank history (keep n)) ref := by
  cases ref with
  | seed q => trivial
  | birth m =>
    rcases hE with hE | hE
    · exact keepRank_of_lt n (show m < history.rank c from hE) hc
    · exact ⟨c, (EntryRef.birth.inj hE).symm, hc⟩

theorem parent_good {x : history.NonseedOccurrence} (hx : keep n x) :
    RefGood (KeepRank history (keep n)) (raw.parent x).atom.ref :=
  good_of_le n hx (Or.inl (raw.parent x).atom.earlier)

theorem atom_good {x : history.NonseedOccurrence} (hx : keep n x) (a : history.EarlierAtom x) :
    RefGood (KeepRank history (keep n)) a.ref :=
  good_of_le n hx (Or.inl a.earlier)

theorem decoration_good {x : history.NonseedOccurrence} (hx : keep n x) {po co : Position 2}
    (d : ParentDecoration history x po co) :
    ∀ c, d = .represented c → ∀ cell member,
      RefGood (KeepRank history (keep n)) (commitAtom c cell member).ref :=
  fun c _ cell member => atom_good n hx (commitAtom c cell member)

/-- Bound choice references of a registration below `n` are good. -/
theorem choice_good {x : history.NonseedOccurrence} (hx : keep n x)
    (r : AuthRegistration history x) : ChoiceRefsGood (KeepRank history (keep n)) r.source := by
  have hb := r.choice_bound
  generalize r.source = s at hb ⊢
  cases s with
  | receiver => trivial
  | selectStation role choice =>
    intro ref hr
    subst hr
    obtain ⟨i, -, hrest⟩ := hb
    exact good_of_le n hx hrest.2.2
  | selectReturn role choice => exact good_of_le n hx (Or.inl hb.2)
  | dispatch role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact good_of_le n hx (Or.inl hE)
    · exact good_of_le n hx (Or.inr (hE.trans hb.1))
  | outgoing role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact good_of_le n hx (Or.inl hE)
    · exact good_of_le n hx (Or.inr (hE.trans hb.1))

/-- HEAD references of a receiver registration below `n` are good. -/
theorem head_good {x : history.NonseedOccurrence} (hx : keep n x)
    (r : AuthRegistration history x) : HeadGood (KeepRank history (keep n)) r.source := by
  have hb := r.root_bound
  rcases hs : r.source with ⟨context, role⟩ | ⟨role, choice⟩ | ⟨role, choice⟩ | role | role
  · rw [hs] at hb
    obtain ⟨⟨head, hhead, hle, -, -⟩, -⟩ := hb
    change RefGood (KeepRank history (keep n)) context.head
    rw [hhead]
    exact ⟨head, rfl, lt_of_le_of_lt hle hx⟩
  all_goals trivial

/-! ### The raw skeleton of the prefix history -/

/-- The raw parent atom of `y`, that of `(K raw n).src y`. -/
def parentAtom (y : (K raw n).hist.NonseedOccurrence) : (K raw n).hist.EarlierAtom y :=
  atom_reindex (hlook raw n) (hlt n) (good_src raw n y) (hy raw n y)
    (raw.parent ((K raw n).src y)).atom (parent_good raw n ((K raw n).src_keep y))

def rawT : RawSkeleton (K raw n).hist where
  sourceAlias y := ⟨(raw.sourceAlias ((K raw n).src y)).val, by
    rw [(raw.sourceAlias ((K raw n).src y)).property, (K raw n).placement_src]⟩
  parent y := {
    atom := parentAtom raw n y
    direction := (raw.parent ((K raw n).src y)).direction
    adjacent := by
      rw [← (K raw n).placement_src y]
      exact (raw.parent ((K raw n).src y)).adjacent
    positive := by
      rw [← (K raw n).placement_src y]
      exact (raw.parent ((K raw n).src y)).positive }

theorem rawT_ref (y : (K raw n).hist.NonseedOccurrence) :
    ((rawT raw n).parent y).atom.ref = (raw.parent ((K raw n).src y)).atom.ref :=
  EntryRef.reindex_id _

/-! ## 3. The tower as a complete ancestry of the prefix history -/

variable (T : Tower raw n)

theorem reg_congr {x x' : history.NonseedOccurrence} (h : x = x') (hx : history.rank x < n)
    (hx' : history.rank x' < n) : (T.1 x hx).source = (T.1 x' hx').source := by
  subst h
  rfl

/-- The registration of `y`, the tower's registration of `(K raw n).src y`. -/
def regT (y : (K raw n).hist.NonseedOccurrence) : AuthRegistration (K raw n).hist y :=
  registration_reindex (hlook raw n) (hlt n) (good_src raw n y) (hy raw n y)
    (T.1 ((K raw n).src y) ((K raw n).src_keep y)) ((K raw n).placement_src y).symm
    (choice_good n ((K raw n).src_keep y) _) (head_good n ((K raw n).src_keep y) _)

/-- The prefix registration has literally the tower's source. -/
theorem regT_source (y : (K raw n).hist.NonseedOccurrence) :
    (regT raw n T y).source = (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  Tile.Construction.Tower.PullbackAncestry.authSource_reindex_id _

/-- **The tower is a complete ancestry of the prefix history.** -/
def ancT : AuthenticatedAncestry (rawT raw n) where
  registration := regT raw n T
  selected_root y d hd := by
    rw [regT_source] at hd
    obtain ⟨sel, term, role, final, lc, hs, ht, hsel, hrs, hrt, rest⟩ :=
      (T.2 ((K raw n).src y) ((K raw n).src_keep y)).1 d hd
    have hsk : keep n sel := lt_trans hs ((K raw n).src_keep y)
    have htk : keep n term := lt_trans ht ((K raw n).src_keep y)
    refine ⟨(K raw n).occ sel hsk, (K raw n).occ term htk, role, final, lc, ?_, ?_, ?_, ?_, ?_,
      rest⟩
    · rw [hsel, rank_occ raw n hsk]
    · rw [hsel]
      change history.rank sel < (K raw n).hist.rank y
      rw [rank_src raw n y]
      exact hs
    · change (K raw n).hist.rank ((K raw n).occ term htk) < (K raw n).hist.rank y
      rw [rank_occ raw n htk, rank_src raw n y]
      exact ht
    · rw [regT_source, reg_congr raw n T ((K raw n).src_occ hsk) _ hsk]
      exact hrs
    · rw [regT_source, reg_congr raw n T ((K raw n).src_occ htk) _ htk]
      exact hrt
  declared_parent y := by
    rw [regT_source, rawT_ref]
    exact (T.2 ((K raw n).src y) ((K raw n).src_keep y)).2.1.1
  source_edge y := by
    have hE := (T.2 ((K raw n).src y) ((K raw n).src_keep y)).2.1
    rw [regT_source, rawT_ref]
    rcases href : (raw.parent ((K raw n).src y)).atom.ref with a | m
    · left
      have hi := hE.2.1 a href
      rw [href] at hi
      rw [rank_src raw n y]
      exact hi
    · right
      obtain ⟨p, hp, hpm, hedge⟩ := hE.2.2 m href
      have hpk : keep n p := lt_trans hp ((K raw n).src_keep y)
      refine ⟨(K raw n).occ p hpk, ?_, ?_⟩
      · rw [rank_occ raw n hpk, hpm]
      · rw [regT_source, reg_congr raw n T ((K raw n).src_occ hpk) _ hpk, rank_src raw n y]
        exact hedge
  represented_parent y q hq := by
    rw [rawT_ref, rank_src raw n q] at hq
    have hp : history.rank ((K raw n).src q) < history.rank ((K raw n).src y) := by
      have he := (raw.parent ((K raw n).src y)).atom.earlier
      rw [hq] at he
      exact he
    have hd := (T.2 ((K raw n).src y) ((K raw n).src_keep y)).2.2.1 ((K raw n).src q) hp hq
    let d := Classical.choice hd
    have d' := decoration_reindex (hlook raw n) (hlt n) (good_src raw n y) (hy raw n y) d
      (decoration_good n ((K raw n).src_keep y) d)
    rw [regT_source raw n T q, regT_source raw n T y]
    exact d'

theorem ancT_source (y : (K raw n).hist.NonseedOccurrence) :
    ((ancT raw n T).registration y).source =
      (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  regT_source raw n T y

/-! ## 4. Back to the original history -/

theorem hlook' : ∀ m, (∃ z : (K raw n).hist.NonseedOccurrence, (K raw n).hist.rank z = m) →
    history.lookup (id m) = (K raw n).hist.lookup m := by
  rintro m ⟨z, rfl⟩
  rw [show id ((K raw n).hist.rank z) = history.rank ((K raw n).src z) from rank_src raw n z,
    SourceHistory.lookup_rank, SourceHistory.lookup_rank, (K raw n).placement_src]

theorem atom_good' {y : (K raw n).hist.NonseedOccurrence} (a : (K raw n).hist.EarlierAtom y) :
    RefGood (fun m => ∃ z : (K raw n).hist.NonseedOccurrence, (K raw n).hist.rank z = m) a.ref := by
  rcases hr : a.ref with q | m
  · trivial
  · have hb := a.bound
    rw [hr] at hb
    change (K raw n).hist.lookup m = some (a.position, a.tile) at hb
    obtain ⟨z, hz, -, -⟩ := lookup_some (K raw n).hist hb
    exact ⟨z, hz⟩

/-- A decorated Commit on the prefix history, at the original occurrence. -/
def commitBack {y : (K raw n).hist.NonseedOccurrence} {b : Position 2}
    (dc : DecoratedCommit (K raw n).hist y b) : DecoratedCommit history ((K raw n).src y) b :=
  commit_reindex (hlook' raw n) (fun _ _ _ _ h => h) ⟨y, rfl⟩ (rank_src raw n y).symm dc
    (fun cell member => atom_good' raw n (commitAtom dc cell member))

end Prefix

/-! ## 5. Setting B from setting A: the sender Commit -/

/-- **`SenderCommitB`** (review the source analysis §3;
`Tile.Construction.Tower.BirthStep.SenderCommitB`): every outgoing occurrence registered in a
corrected tower has, in its own finite past, a decorated Commit of its owner block.  Setting A
(`senderCommit_outgoing` with the unconditional chain facts) on the prefix history of the tower
height, returned by `commitBack`. -/
theorem senderCommitB : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed := by
  intro source history raw n T p hp o hs
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source = .outgoing o := by
    rw [ancT_source, reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  obtain ⟨-, -, -, -, -, -, -, -, -, dc, -, -⟩ :=
    Tile.Construction.Labels.SenderOutputs.senderCommit_outgoing
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      (ancT raw n T) _ o hreg
  rw [hreg] at dc
  have dc' := commitBack raw n dc
  rw [(K raw n).src_occ hp] at dc'
  exact ⟨dc'⟩

end

#print axioms count_eq_self
#print axioms rank_occ
#print axioms ancT
#print axioms ancT_source
#print axioms commitBack
#print axioms senderCommitB

end Tile.Construction.Tower.Ancestry
