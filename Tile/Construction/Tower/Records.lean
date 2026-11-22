/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Rigid

/-! Records of the tower limit (`docs/r5-m3-tower-limit-proof.md` §§2.5–2.7, with
level snapshots).

The record of a limit occurrence `y` at site `v` is the record of `v` in its
snapshot stage `N = snap v`, strictly reindexed by `g N`. Every reference the
record uses is a chronology need (`DNeed`) of the snapshot occurrence, hence
order-preserved by `g N` (`Good`), so the pointed transports apply.
Cross-occurrence clauses read the limit record of another site `p`; that is the
`g N`-reindex of `p`'s stage-`N` record (`coh`) because `p` has level at most
that of `v` and is bound, or has the same level (then the same snapshot): an
unbound raw parent has a nonreceiver child of its own owner (`lvl_edge_unbound`),
and SELECT roots, terminals are bound. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.Sites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.RecordReindex
open Tile.Construction.Tower.AuthEdgeReindex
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

namespace TowerData
variable (T : TowerData code hcode hseed)

/-! ## Snapshots and the limit record of a site -/

theorem snapStage_mono {m m' : ℕ} (h : m ≤ m') : T.snapStage m ≤ T.snapStage m' := by
  apply Finset.sup_mono
  intro p hp
  have hp' := (T.F_fin m).mem_toFinset.mp hp
  exact (T.F_fin m').mem_toFinset.mpr ⟨hp'.1,le_trans hp'.2 h⟩

theorem snap_le_of_lvl {n : ℕ} {p o : T.Occ n} (h : T.lvl (T.reg n p) ≤ T.lvl (T.reg n o)) :
    T.snap (T.pos n p) ≤ T.snap (T.pos n o) := by
  apply T.snapStage_mono
  rw [T.M_pos,T.M_pos]
  exact h

theorem snap_eq_of_lvl {n : ℕ} {p o : T.Occ n} (h : T.lvl (T.reg n p) = T.lvl (T.reg n o)) :
    T.snap (T.pos n p) = T.snap (T.pos n o) := by
  unfold snap
  rw [T.M_pos,T.M_pos,h]

/-- The limit record of a site: its snapshot record, reindexed. -/
def R (v : T.Site) : AuthSource code hcode hseed :=
  AuthSource.reindex (T.g (T.snap v.1)) (T.reg (T.snap v.1) (T.snapOcc v.2))

theorem coh_stage {s n : ℕ} (hsn : s ≤ n) (o : T.Occ s) (p : T.Occ n) (hp : T.pos n p = T.pos s o)
    (hb : ¬ Unbound (T.reg n p) ∨ s = n) :
    AuthSource.reindex (T.g n) (T.reg n p) = AuthSource.reindex (T.g s) (T.reg s o) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hsn
  have hocc := T.iter_occ_of_pos s k hp
  have hsrc := T.source_iter s k o
  rw [hocc] at hsrc
  rcases hb with hb | hb
  · have hb0 := bound_backward hsrc hb
    rw [strict hb0 hsrc,reindex_comp_bound _ _ hb0,T.g_iter]
  · obtain rfl : k = 0 := by omega
    have : p = o := T.occ_eq hp
    subst this
    rfl

/-- The limit record of a site read at a later stage, for a bound record or the snapshot. -/
theorem coh {n : ℕ} (p : T.Occ n) (hle : T.snap (T.pos n p) ≤ n)
    (hb : ¬ Unbound (T.reg n p) ∨ T.snap (T.pos n p) = n) :
    T.R (T.site n p) = AuthSource.reindex (T.g n) (T.reg n p) :=
  (T.coh_stage hle (T.snapOcc (T.present_pos n p)) p (T.snapOcc_pos _).symm hb).symm

theorem R_owner (v : T.Site) : (T.R v).owner = T.owner v.1 := by
  unfold R
  rw [owner_reindex,← T.owner_pos,T.snapOcc_pos]

/-! ## The snapshot of a limit occurrence -/

/-- The site of a limit occurrence. -/
abbrev lsite (y : T.LH.NonseedOccurrence) : T.Site := T.limitHistory.site y

theorem lsite_occL (n : ℕ) (p : T.Occ n) : T.lsite (T.occL n p) = T.site n p :=
  T.limitHistory.site_occ _

theorem occL_eq {n : ℕ} (p : T.Occ n) {y : T.LH.NonseedOccurrence} (h : T.site n p = T.lsite y) :
    T.occL n p = y := by
  unfold occL
  rw [h]
  exact T.limitHistory.occ_site y

theorem site_snapOcc {p : Position 3} (hp : T.Present p) :
    T.site (T.snap p) (T.snapOcc hp) = ⟨p,hp⟩ :=
  Subtype.ext (T.snapOcc_pos hp)

theorem rank_lsite (y : T.LH.NonseedOccurrence) : T.LH.rank y = T.kr (T.lsite y) := by
  have h := T.rank_site (T.lsite y)
  rw [T.limitHistory.occ_site] at h
  exact h

theorem rank_snap (y : T.LH.NonseedOccurrence) :
    T.LH.rank y = T.g (T.snap (T.lsite y).1) (T.rk _ (T.snapOcc (T.lsite y).2)) := by
  rw [T.g_rk,T.site_snapOcc,T.rank_lsite]
  rfl

theorem placement_snap (y : T.LH.NonseedOccurrence) :
    T.LH.placement y = (T.cs (T.snap (T.lsite y).1)).history.placement
        (T.snapOcc (T.lsite y).2) := by
  have h := T.placement_site (T.lsite y)
  rw [T.limitHistory.occ_site] at h
  rw [h]
  exact T.node_eq _ _ (T.snapOcc_pos _)

theorem occL_rank_eq {n : ℕ} (p : T.Occ n) {y : T.LH.NonseedOccurrence}
    (h : T.LH.rank y = T.g n (T.rk n p)) : y = T.occL n p :=
  Tile.Construction.Tower.KeptHistory.rank_injective' T.LH (h.trans (T.rank_occL n p).symm)

/-! ## Good references of a snapshot record -/

section Good
variable {p : Position 3} (hp : T.Present p)

theorem good_of_dneed {m : ℕ} (hm : m ≤ T.rk _ (T.snapOcc hp))
    (he : ∀ z : T.Occ (T.snap p), T.rk _ z = m → z ≠ T.snapOcc hp → T.DNeed _ z (T.snapOcc hp)) :
    T.Good (T.snap p) (T.snapOcc hp) m := by
  rcases Nat.lt_or_eq_of_le hm with hlt | heq
  · obtain ⟨z,hz0⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt (T.cs (T.snap p)).history
      hlt
    have hz : T.rk _ z = m := hz0
    have hne : z ≠ T.snapOcc hp := by
      rintro rfl
      change T.rk _ (T.snapOcc hp) = m at hz
      omega
    refine ⟨⟨z,hz⟩,fun _ => ?_⟩
    have hedge := T.edge_of_dneed hp (he z hz hne)
    rw [← hz,T.g_rk _ z,T.g_rk _ (T.snapOcc hp),T.site_snapOcc]
    exact T.kr_edge (x := T.site _ z) (y := ⟨p,hp⟩) hedge
  · subst heq
    exact T.good_self _ _

theorem ref_good {ref : EntryRef}
    (hle : (T.cs (T.snap p)).history.Earlier ref (T.snapOcc hp) ∨
      ref = .birth (T.rk _ (T.snapOcc hp)))
    (he : ∀ z : T.Occ (T.snap p), ref = .birth (T.rk _ z) → z ≠ T.snapOcc hp →
      T.DNeed _ z (T.snapOcc hp)) :
    Tile.Construction.Tower.BindingReindex.RefGood (T.Good (T.snap p) (T.snapOcc hp)) ref := by
  cases ref with
  | seed q => trivial
  | birth m =>
    have hm : m ≤ T.rk _ (T.snapOcc hp) := by
      rcases hle with h | h
      · exact Nat.le_of_lt h
      · exact le_of_eq (EntryRef.birth.inj h)
    exact T.good_of_dneed hp hm (fun z hz hne => he z (by rw [hz]) hne)

theorem parent_good :
    Tile.Construction.Tower.BindingReindex.RefGood (T.Good (T.snap p) (T.snapOcc hp))
      ((T.cs (T.snap p)).raw.parent (T.snapOcc hp)).atom.ref :=
  T.ref_good hp (Or.inl ((T.cs (T.snap p)).raw.parent (T.snapOcc hp)).atom.earlier)
    (fun _ hz _ => Or.inl hz)

theorem choice_good :
    Tile.Construction.Tower.BindingReindex.ChoiceRefsGood (T.Good (T.snap p) (T.snapOcc hp))
      (T.reg _ (T.snapOcc hp)) := by
  have hb := ((T.cs (T.snap p)).ancestry.registration (T.snapOcc hp)).choice_bound
  have hd : ∀ ref, Tile.Construction.Tower.ReferenceOwner.choiceRef (T.reg _ (T.snapOcc hp)) =
      some ref →
      ((T.cs (T.snap p)).history.Earlier ref (T.snapOcc hp) ∨
        ref = .birth (T.rk _ (T.snapOcc hp))) →
      Tile.Construction.Tower.BindingReindex.RefGood (T.Good (T.snap p) (T.snapOcc hp)) ref :=
    fun ref hc hle => T.ref_good hp hle
      (fun z hz hne => Or.inr (Or.inr (Or.inl ⟨hc.trans (congrArg some hz),hne⟩)))
  change (T.reg _ (T.snapOcc hp)).ChoiceBound _ _ at hb
  generalize T.reg _ (T.snapOcc hp) = a at hb hd ⊢
  cases a with
  | receiver => trivial
  | selectStation role choice =>
    intro ref hr
    subst hr
    obtain ⟨i,-,hrest⟩ := hb
    exact hd _ rfl hrest.2.2
  | selectReturn role choice => exact hd choice rfl (Or.inl hb.2)
  | dispatch role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact hd ref hr (Or.inl hE)
    · exact hd ref hr (Or.inr (hE.trans hb.1))
  | outgoing role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact hd ref hr (Or.inl hE)
    · exact hd ref hr (Or.inr (hE.trans hb.1))

theorem head_good :
    Tile.Construction.Tower.BindingReindex.HeadGood (T.Good (T.snap p) (T.snapOcc hp))
        (T.reg _ (T.snapOcc hp)) := by
  have hb := ((T.cs (T.snap p)).ancestry.registration (T.snapOcc hp)).root_bound
  change (T.reg _ (T.snapOcc hp)).RootBound _ _ at hb
  generalize hs : T.reg _ (T.snapOcc hp) = a at hb ⊢
  cases a with
  | receiver context role =>
    obtain ⟨⟨head,hhead,hle,-⟩,-⟩ := hb
    change Tile.Construction.Tower.BindingReindex.RefGood _ context.head
    apply T.ref_good hp
    · rw [hhead]
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact Or.inl h
      · exact Or.inr (congrArg EntryRef.birth h)
    · intro z hz hne
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨context,role,hs,hz,hne⟩)))
  | _ => trivial

theorem decoration_good {q : T.Occ (T.snap p)}
    (hq : ((T.cs (T.snap p)).raw.parent (T.snapOcc hp)).atom.ref = .birth (T.rk _ q)) :
    ∀ c, (T.cs (T.snap p)).ancestry.represented_parent (T.snapOcc hp) q hq = .represented c →
      ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood
          (T.Good (T.snap p) (T.snapOcc hp))
        (commitAtom c cell member).ref := by
  intro c hc cell member
  exact T.ref_good hp (Or.inl (commitAtom c cell member).earlier)
    (fun z hz _ => Or.inr (Or.inl ⟨q,hq,c,cell,member,hc,hz⟩))

end Good

/-! ## The limit raw skeleton and registrations -/

/-- Shorthand: the snapshot stage and occurrence of a limit occurrence. -/
abbrev NY (y : T.LH.NonseedOccurrence) : ℕ := T.snap (T.lsite y).1

abbrev XY (y : T.LH.NonseedOccurrence) : T.Occ (T.NY y) := T.snapOcc (T.lsite y).2

theorem lookY (y : T.LH.NonseedOccurrence) :
    ∀ m, T.Good (T.NY y) (T.XY y) m → T.LH.lookup (T.g (T.NY y) m) =
      (T.cs (T.NY y)).history.lookup m :=
  T.good_lookup _ _

theorem ltY (y : T.LH.NonseedOccurrence) :
    ∀ m, T.Good (T.NY y) (T.XY y) m → m < (T.cs (T.NY y)).history.rank (T.XY y) →
      T.g (T.NY y) m < T.g (T.NY y) ((T.cs (T.NY y)).history.rank (T.XY y)) :=
  T.good_lt _ _

/-- The raw parent atom of a limit occurrence. -/
def parentAtomL (y : T.LH.NonseedOccurrence) : T.LH.EarlierAtom y :=
  Tile.Construction.Tower.PointedReindex.atom_reindex (T.lookY y) (T.ltY y) (T.rank_snap y)
    ((T.cs (T.NY y)).raw.parent (T.XY y)).atom (T.parent_good (T.lsite y).2)

def rawL : RawSkeleton T.LH where
  sourceAlias y := ⟨((T.cs (T.NY y)).raw.sourceAlias (T.XY y)).val,by
    rw [((T.cs (T.NY y)).raw.sourceAlias (T.XY y)).property,T.placement_snap]⟩
  parent y := {
    atom := T.parentAtomL y
    direction := ((T.cs (T.NY y)).raw.parent (T.XY y)).direction
    adjacent := by
      rw [T.placement_snap]
      exact ((T.cs (T.NY y)).raw.parent (T.XY y)).adjacent
    positive := by
      rw [T.placement_snap]
      exact ((T.cs (T.NY y)).raw.parent (T.XY y)).positive }

theorem rawL_ref (y : T.LH.NonseedOccurrence) :
    ((T.rawL).parent y).atom.ref =
      ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref.reindex (T.g (T.NY y)) := rfl

/-- The registration of a limit occurrence. -/
def regL (y : T.LH.NonseedOccurrence) : AuthRegistration T.LH y :=
  Tile.Construction.Tower.PointedReindex.registration_reindex (T.lookY y) (T.ltY y) (T.rank_snap y)
    ((T.cs (T.NY y)).ancestry.registration (T.XY y)) (T.placement_snap y)
    (T.choice_good (T.lsite y).2) (T.head_good (T.lsite y).2)

theorem regL_source (y : T.LH.NonseedOccurrence) : (T.regL y).source = T.R (T.lsite y) := rfl

theorem regL_occL {n : ℕ} (p : T.Occ n) (hle : T.snap (T.pos n p) ≤ n)
    (hb : ¬ Unbound (T.reg n p) ∨ T.snap (T.pos n p) = n) :
    (T.regL (T.occL n p)).source = AuthSource.reindex (T.g n) (T.reg n p) := by
  rw [T.regL_source,T.lsite_occL]
  exact T.coh p hle hb

theorem snap_pos_XY (y : T.LH.NonseedOccurrence) : T.snap (T.pos _ (T.XY y)) = T.NY y := by
  rw [T.snapOcc_pos]

/-- A stage need of the snapshot occurrence is at its snapshot or earlier. -/
theorem snap_le_need {y : T.LH.NonseedOccurrence} {z : T.Occ (T.NY y)}
    (h : T.DNeed _ z (T.XY y)) : T.snap (T.pos _ z) ≤ T.NY y := by
  have := T.snap_le_of_lvl (T.dneed_lvl h)
  rw [T.snap_pos_XY] at this
  exact this

/-- The parent of a limit occurrence, at the snapshot stage. -/
theorem parent_stage (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    ∃ p : T.Occ (T.NY y),
      ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref = .birth (T.rk _ p) ∧ q = T.occL _ p := by
  have he := ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.earlier
  rw [T.rawL_ref] at hq
  generalize ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref = ref at he hq ⊢
  cases ref with
  | seed r => cases hq
  | birth n =>
    change n < (T.cs (T.NY y)).history.rank (T.XY y) at he
    obtain ⟨p,hp⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt (T.cs (T.NY y)).history he
    refine ⟨p,by rw [← hp]; rfl,T.occL_rank_eq p ?_⟩
    change EntryRef.birth (T.g _ n) = _ at hq
    rw [← (EntryRef.birth.inj hq),← hp]
    rfl

def parentOfL (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) : T.Occ (T.NY y) :=
  choose (T.parent_stage y q hq)

theorem parentOfL_spec (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    ((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref = .birth (T.rk _ (T.parentOfL y q hq)) ∧
      q = T.occL _ (T.parentOfL y q hq) :=
  choose_spec (T.parent_stage y q hq)

theorem owner_parentOfL (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    (T.reg _ (T.parentOfL y q hq)).owner = (T.regL q).source.owner := by
  obtain ⟨-,hq2⟩ := T.parentOfL_spec y q hq
  generalize T.parentOfL y q hq = p at hq2 ⊢
  subst hq2
  rw [T.regL_source,T.R_owner,T.lsite_occL]
  exact (T.owner_pos _ _).symm

/-! ## The limit ancestry -/

theorem selectedRootL (y : T.LH.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hd : (T.regL y).source = .dispatch d) :
    SelectedRootBinding T.regL y d.source.root := by
  change AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y)) = .dispatch d at hd
  rcases hs : T.reg _ (T.XY y) with ⟨context,role⟩ | ⟨role,choice⟩ | ⟨role,choice⟩ | d0 | role
  all_goals rw [hs] at hd
  all_goals try (cases hd; done)
  change AuthSource.dispatch (dispatchReindex (T.g (T.NY y)) d0) = .dispatch d at hd
  cases hd
  obtain ⟨sel,term,role,final,lc,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,
    h18⟩ := (T.cs (T.NY y)).ancestry.selected_root (T.XY y) d0 hs
  replace h4 : T.reg _ sel = .selectStation role (some d0.source.root.selected) := h4
  replace h5 : T.reg _ term = .selectReturn final lc := h5
  have hdsel : T.DNeed _ sel (T.XY y) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d0,hs,h1⟩))))
  have hdterm : T.DNeed _ term (T.XY y) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d0,final,lc,hs,h5,by rw [← h7,h12],h3⟩)))))
  have hgsel : T.Good _ (T.XY y) (T.rk _ sel) :=
    T.good_of_dneed (T.lsite y).2 (by rw [h1] at h2; exact Nat.le_of_lt h2)
      (fun z hz _ => by rw [T.rk_injective hz]; exact hdsel)
  have hgterm : T.Good _ (T.XY y) (T.rk _ term) :=
    T.good_of_dneed (T.lsite y).2 (Nat.le_of_lt h3)
      (fun z hz _ => by rw [T.rk_injective hz]; exact hdterm)
  have hsel : (T.regL (T.occL _ sel)).source =
      AuthSource.reindex (T.g (T.NY y)) (T.reg _ sel) :=
    T.regL_occL sel (T.snap_le_need hdsel) (Or.inl (by rw [h4]; intro h; cases h))
  have hterm : (T.regL (T.occL _ term)).source =
      AuthSource.reindex (T.g (T.NY y)) (T.reg _ term) :=
    T.regL_occL term (T.snap_le_need hdterm) (Or.inl (by rw [h5]; exact id))
  change SelectedRootBinding T.regL y
    (SourceTransport.dispatchPiece (T.g (T.NY y)) d0.source).root
  rw [Tile.Construction.Tower.HseKeptAncestry.dispatchPiece_root]
  refine ⟨T.occL _ sel,T.occL _ term,SelectStationRole.reindex (T.g (T.NY y)) role,
    SelectReturnRole.reindex (T.g (T.NY y)) final,lc.reindex (T.g (T.NY y)),?_,?_,?_,?_,?_,h6,?_,
    h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩
  · change d0.source.root.selected.reindex (T.g (T.NY y)) = _
    rw [h1,T.rank_occL]
    rfl
  · change T.LH.Earlier (d0.source.root.selected.reindex (T.g (T.NY y))) y
    rw [h1] at h2 ⊢
    change T.g _ (T.rk _ sel) < T.LH.rank y
    rw [T.rank_snap y]
    exact T.ltY y _ hgsel h2
  · change T.LH.rank (T.occL _ term) < T.LH.rank y
    rw [T.rank_occL,T.rank_snap y]
    exact T.ltY y _ hgterm h3
  · rw [hsel,h4]
    rfl
  · rw [hterm,h5]
    rfl
  · change role.word.reindex (T.g (T.NY y)) = final.word.reindex (T.g (T.NY y))
    rw [h7]

theorem sourceEdgeL (y : T.LH.NonseedOccurrence) :
    (T.regL y).source.Initial ((T.rawL).parent y).atom.ref (.birth (T.LH.rank y)) ∨
    ∃ parent : T.LH.NonseedOccurrence,
      ((T.rawL).parent y).atom.ref = .birth (T.LH.rank parent) ∧
      AuthSourceEdge (.birth (T.LH.rank y)) (T.regL parent).source (T.regL y).source := by
  rcases (T.cs (T.NY y)).ancestry.source_edge (T.XY y) with hi | ⟨p,hp,he⟩
  · left
    have hi' := initial_reindex (T.g (T.NY y)) hi
    rw [T.rank_snap y]
    exact hi'
  · right
    have hd : T.DNeed _ p (T.XY y) := Or.inl hp
    have hreg : (T.regL (T.occL _ p)).source = AuthSource.reindex (T.g (T.NY y)) (T.reg _ p) := by
      apply T.regL_occL p (T.snap_le_need hd)
      by_cases hu : Unbound (T.reg _ p)
      · right
        rw [T.snap_eq_of_lvl (T.lvl_edge_unbound he hu),T.snap_pos_XY]
      · exact Or.inl hu
    refine ⟨T.occL _ p,?_,?_⟩
    · rw [T.rawL_ref,hp,T.rank_occL]
      rfl
    · rw [hreg,T.regL_source,T.rank_snap y]
      exact authSourceEdge_reindex (T.g (T.NY y)) he

/-- The parent decoration of a limit occurrence. -/
def decorationL (y q : T.LH.NonseedOccurrence)
    (hq : ((T.rawL).parent y).atom.ref = .birth (T.LH.rank q)) :
    Tile.Construction.Prefix.DecoderWitness.ParentDecoration T.LH y (T.regL q).source.owner
        (T.regL y).source.owner :=
  Tile.Construction.Tower.HseKeptAncestry.castDecoration (T.owner_parentOfL y q hq)
      (owner_reindex _ _).symm
    (Tile.Construction.Tower.PointedReindex.decoration_reindex (T.lookY y) (T.ltY y) (T.rank_snap y)
      ((T.cs (T.NY y)).ancestry.represented_parent (T.XY y) (T.parentOfL y q hq)
        (T.parentOfL_spec y q hq).1)
      (T.decoration_good (T.lsite y).2 _))

def ancL : AuthenticatedAncestry T.rawL where
  registration := T.regL
  selected_root := T.selectedRootL
  declared_parent y := by
    change (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))).DeclaredParent
      (((T.cs (T.NY y)).raw.parent (T.XY y)).atom.ref.reindex (T.g (T.NY y)))
    exact declaredParent_reindex _ ((T.cs (T.NY y)).ancestry.declared_parent (T.XY y))
  source_edge := T.sourceEdgeL
  represented_parent := T.decorationL

theorem ancL_source (y : T.LH.NonseedOccurrence) :
    ((T.ancL).registration y).source = T.R (T.lsite y) := rfl

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.coh
open Tile.Construction.Tower.Sites in
#print axioms TowerData.rawL
open Tile.Construction.Tower.Sites in
#print axioms TowerData.ancL
