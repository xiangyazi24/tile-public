/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTowerLimitCertificate
import Tile.Section4.Round3.R5StarSemantics

/-! Stage inclusions into the tower's chosen level-snapshot certificate.
The factor lemmas below retain the actual Commit cells and atom references.
They cancel a common transport only towards its canonical reindex. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTowerSites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource R5StarDecoderWitness
open R5StarRecordReindex R5StarRecipeReindex R5StarHseKeptMaterials
open R5StarLineageTransport SourceMaterial Classical
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Factor
variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence}

theorem atom_factor {oldAtom : before.EarlierAtom a} {midAtom : intermediate.EarlierAtom b}
    {newAtom : after.EarlierAtom c} (f g : Nat → Nat)
    (leading : CertificateTransport.Atom f oldAtom midAtom)
    (canonical : CertificateTransport.Atom (g ∘ f) oldAtom newAtom) :
    CertificateTransport.Atom g midAtom newAtom := by
  obtain ⟨ha,hp,ht⟩ := leading
  obtain ⟨hc,hq,hu⟩ := canonical
  refine ⟨?_,hq.trans hp.symm,hu.trans ht.symm⟩
  rw [ha,← EntryRef.reindex_comp]
  exact hc

theorem commit_factor {ownerA ownerB ownerC : Position 2}
    {oldCommit : DecoratedCommit before a ownerA}
    {midCommit : DecoratedCommit intermediate b ownerB}
    {newCommit : DecoratedCommit after c ownerC} (f g : Nat → Nat)
    (leading : CertificateTransport.Commit f oldCommit midCommit)
    (canonical : CertificateTransport.Commit (g ∘ f) oldCommit newCommit) :
    CertificateTransport.Commit g midCommit newCommit := by
  unfold CertificateTransport.Commit at leading canonical ⊢
  obtain ⟨oa,ta,sa,ca,aa⟩ := leading
  obtain ⟨oc,tc,sc,cc,ac⟩ := canonical
  refine ⟨oc.trans oa.symm,tc.trans ta.symm,sc.trans sa.symm,cc.trans ca.symm,?_⟩
  intro cell hm hn
  have ho : oldCommit.commit.witness.ContainsCell cell := by
    simpa only [ExactDecoderWitness.ContainsCell,ca] using hm
  exact atom_factor f g (aa cell ho hm) (ac cell ho hn)

theorem decoration_factor {parentA childA parentB childB parentC childC : Position 2}
    {oldDecoration : ParentDecoration before a parentA childA}
    {midDecoration : ParentDecoration intermediate b parentB childB}
    {newDecoration : ParentDecoration after c parentC childC} (f g : Nat → Nat)
    (leading : CertificateTransport.Decoration f oldDecoration midDecoration)
    (canonical : CertificateTransport.Decoration (g ∘ f) oldDecoration newDecoration) :
    CertificateTransport.Decoration g midDecoration newDecoration := by
  unfold CertificateTransport.Decoration at leading canonical ⊢
  obtain ⟨pa,ca,leading⟩ := leading
  obtain ⟨pc,cc,canonical⟩ := canonical
  refine ⟨pc.trans pa.symm,cc.trans ca.symm,?_⟩
  cases oldDecoration <;> cases midDecoration <;> cases newDecoration <;>
    first | trivial | exact leading.elim | exact canonical.elim |
      exact commit_factor f g leading canonical
variable {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {ancC : AuthenticatedAncestry rawC}

theorem registered_factor {ownerA ownerB ownerC : Position 2}
    {srcA srcB srcC : AuthSource code hcode hseed}
    {ra : RegisteredEarlier ancA a ownerA srcA} {rb : RegisteredEarlier ancB b ownerB srcB}
    {rc : RegisteredEarlier ancC c ownerC srcC} (f g : Nat → Nat)
    (ab : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (ac : before.NonseedOccurrence → after.NonseedOccurrence)
    (bc : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (hm : ∀ x, ac x = bc (ab x))
    (hs : srcC = AuthSource.reindex (g ∘ f) srcA)
    (leading : CertificateTransport.Registered f ab ra rb)
    (canonical : CertificateTransport.Registered (g ∘ f) ac ra rc) :
    CertificateTransport.Registered g bc rb rc := by
  refine ⟨canonical.1.trans ((hm _).trans (congrArg bc leading.1.symm)),?_,
    decoration_factor f g leading.2.2 canonical.2.2⟩
  rw [hs]
  exact factor leading.2.1

theorem source_list_factor (f g : Nat → Nat)
    {xs ys : List (AuthSource code hcode hseed)}
    (h : List.Forall₂ (SourceTransport.Source f) xs ys) :
    List.Forall₂ (SourceTransport.Source g) ys (xs.map (AuthSource.reindex (g ∘ f))) := by
  induction h with
  | nil => exact .nil
  | cons hs rest ih => exact .cons (factor hs) ih

private theorem forall₂_mem_left {α β : Type*} {rel : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ rel xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, rel x y := by
  induction h with
  | nil => cases hy
  | @cons x z xs zs hx rest ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x,by simp,hx⟩
    · obtain ⟨x',hm,hr⟩ := ih hy
      exact ⟨x',List.mem_cons_of_mem _ hm,hr⟩

/-- Reverse transport is valid towards the strict canonical source list.
The endpoint writer/list equations are essential; two arbitrary refinements
of a pending source do not admit this factorization. -/
theorem realized_factor {ownerA ownerB ownerC : Position 2}
    {targetA targetB targetC : Stage code} {needA needB needC : Need}
    {recipeA : Recipe code hcode hseed targetA needA}
    {recipeB : Recipe code hcode hseed targetB needB}
    {recipeC : Recipe code hcode hseed targetC needC}
    {ra : Realized ancA a ownerA recipeA} {rb : Realized ancB b ownerB recipeB}
    {rc : Realized ancC c ownerC recipeC} (f g : Nat → Nat)
    (ab : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (ac : before.NonseedOccurrence → after.NonseedOccurrence)
    (bc : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (hm : ∀ x, ac x = bc (ab x))
    (hw : recipeC.writer = recipeA.writer.map (AuthSource.reindex (g ∘ f)))
    (ha : recipeC.auxiliary = recipeA.auxiliary.map (AuthSource.reindex (g ∘ f)))
    (leading : CertificateTransport.Realized f ab ra rb)
    (canonical : CertificateTransport.Realized (g ∘ f) ac ra rc) :
    CertificateTransport.Realized g bc rb rc := by
  obtain ⟨wab,aab,rab,xab⟩ := leading
  obtain ⟨wac,aac,rac,xac⟩ := canonical
  refine ⟨?_,?_,?_,?_⟩
  · rw [hw]
    cases hwa : recipeA.writer <;> cases hwb : recipeB.writer
    all_goals simp only [hwa,hwb,Option.map_none,Option.map_some] at wab ⊢
    all_goals first | trivial | exact wab.elim | exact factor wab
  · rw [ha]
    exact source_list_factor f g aab
  · intro srcB hb srcC hc
    cases hwa : recipeA.writer with
    | none => simp only [hwa,hb] at wab
    | some srcA =>
      have hca : recipeC.writer = some (AuthSource.reindex (g ∘ f) srcA) := by
        rw [hw,hwa]; rfl
      have he : srcC = AuthSource.reindex (g ∘ f) srcA := Option.some.inj (hc.symm.trans hca)
      exact registered_factor f g ab ac bc hm he (rab srcA hwa srcB hb) (rac srcA hwa srcC hc)
  · intro srcB hb
    obtain ⟨srcA,hmA,-⟩ := forall₂_mem_left aab hb
    obtain ⟨mid,hmB,hAB⟩ := xab srcA hmA
    have heB : mid = srcB := auxiliary_subsingleton recipeB _ hmB _ hb
    subst heB
    obtain ⟨srcC,hmC,hAC⟩ := xac srcA hmA
    have heC : srcC = AuthSource.reindex (g ∘ f) srcA := by
      have hmem := hmC
      rw [ha] at hmem
      obtain ⟨srcA',hmA',he⟩ := List.mem_map.mp hmem
      have hsame : srcA' = srcA := auxiliary_subsingleton recipeA _ hmA' _ hmA
      exact he.symm.trans (congrArg _ hsame)
    exact ⟨srcC,hmC,registered_factor f g ab ac bc hm heC hAB hAC⟩

/-- Material factorization retains the canonical recipes' exact source shapes. -/
theorem material_factor {targetA targetB targetC : Stage code}
    {ma : EntryMaterial ancA a targetA} {mb : EntryMaterial ancB b targetB}
    {mc : EntryMaterial ancC c targetC} (f g : Nat → Nat)
    (ab : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (ac : before.NonseedOccurrence → after.NonseedOccurrence)
    (bc : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (hm : ∀ x, ac x = bc (ab x))
    (hw : ∀ i j, j.val = i.val → (mc.recipe j).writer =
      (ma.recipe i).writer.map (AuthSource.reindex (g ∘ f)))
    (ha : ∀ i j, j.val = i.val → (mc.recipe j).auxiliary =
      (ma.recipe i).auxiliary.map (AuthSource.reindex (g ∘ f)))
    (leading : CertificateTransport.Material f ab ma mb)
    (canonical : CertificateTransport.Material (g ∘ f) ac ma mc) :
    CertificateTransport.Material g bc mb mc := by
  refine ⟨canonical.1.trans ((hm _).trans (congrArg bc leading.1.symm)),
    canonical.2.1.trans leading.2.1.symm,?_⟩
  intro i j hij
  let ia : Fin (needs hcode hseed targetA).length :=
    ⟨i.val,by rw [← leading.2.1]; exact i.isLt⟩
  exact realized_factor f g ab ac bc hm (hw ia j hij) (ha ia j hij)
    (leading.2.2 ia i rfl) (canonical.2.2 ia j hij)
end Factor

theorem writer_castNeed {target : Stage code} {need need' : Need} (he : need = need')
    (recipe : Recipe code hcode hseed target need) :
    (castNeed he recipe).writer = recipe.writer := by
  subst he
  rfl

theorem auxiliary_castNeed {target : Stage code} {need need' : Need} (he : need = need')
    (recipe : Recipe code hcode hseed target need) :
    (castNeed he recipe).auxiliary = recipe.auxiliary := by
  subst he
  rfl


theorem unbound_stage_isSome {a : AuthSource code hcode hseed} (ha : Unbound a) :
    (stage a).isSome = true := by
  cases a with
  | receiver => exact ha.elim
  | selectReturn => exact ha.elim
  | selectStation => rfl
  | outgoing => rfl
  | dispatch r => rcases r with ⟨ref,par,src,idx,ch,ce⟩; cases src <;> rfl

theorem stage_isSome_transport {f : Nat → Nat} {a b : AuthSource code hcode hseed}
    (h : SourceTransport.Source f a b) : (stage b).isSome = (stage a).isSome := by
  by_cases hu : Unbound a
  · rw [unbound_stage_isSome hu,unbound_stage_isSome (unbound_forward h hu)]
  · rw [strict hu h,stage_reindex]
    cases stage a <;> rfl

/-- Compute an option eliminator while retaining its original equality witness. -/
private theorem option_rec_eq_some {α : Type*} {β : Sort*} {o : Option α}
    (x : α) (hx : o = some x) (noneCase : o = none → β)
    (someCase : ∀ a, o = some a → β) :
    Option.rec (motive := fun z => o = z → β) noneCase someCase o rfl = someCase x hx := by
  cases hx
  rfl

private theorem eq_rec_prop_apply {α : Sort*} {β : Sort*} {a b : α} {P : α → Prop}
    (he : a = b) (f : P a → β) (p : P b) :
    (Eq.rec (motive := fun x _ => P x → β) f he) p = f (he.symm ▸ p) := by
  cases he
  rfl

namespace TowerData
variable (T : TowerData code hcode hseed)

/-- The same physical occurrence has one image in the limit history. -/
theorem occL_of_pos {n s : Nat} {o : T.Occ n} {q : T.Occ s}
    (hp : T.pos s q = T.pos n o) : T.occL s q = T.occL n o := by
  apply T.occL_eq
  rw [T.lsite_occL]
  exact Subtype.ext hp

theorem occL_iter (n k : Nat) (o : T.Occ n) :
    T.occL (n+k) ((T.iter n k).occurrence o) = T.occL n o :=
  T.occL_of_pos (T.iter_pos n k o)

/-- Canonical snapshot sources receive the actual source of any stage. -/
theorem source_span {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) :
    SourceTransport.Source (T.g n) (T.reg n o)
      (AuthSource.reindex (T.g s) (T.reg s q)) := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hs := T.source_iter n k o
    rw [T.iter_occ_of_pos n k hp] at hs
    have hc := source_comp (T.iter n k).history.rankMap (T.g (n+k)) _ _ _ hs
      (source_reindex (T.g (n+k)) (T.reg (n+k) q))
    rw [T.g_iter] at hc
    exact hc
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hs := T.source_iter s k q
    rw [T.iter_occ_of_pos s k hp.symm] at hs
    have hc := factor (g := T.g (s+k)) hs
    rw [T.g_iter] at hc
    exact hc

theorem source_cocone (n : Nat) (o : T.Occ n) :
    SourceTransport.Source (T.g n) (T.reg n o) (T.regL (T.occL n o)).source := by
  change SourceTransport.Source _ _
    (AuthSource.reindex (T.g (T.NY (T.occL n o))) (T.reg _ (T.XY (T.occL n o))))
  apply T.source_span
  change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
  rw [T.snapOcc_pos,T.lsite_occL]
  rfl

/-- A finite parent atom factors towards its fixed canonical limit atom. -/
theorem parent_transport {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) {finish : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed finish} {child : H.NonseedOccurrence}
    (atom : H.EarlierAtom child)
    (canonical : CertificateTransport.Atom (T.g s) ((T.cs s).raw.parent q).atom atom) :
    CertificateTransport.Atom (T.g n) ((T.cs n).raw.parent o).atom atom := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hn := (T.iter n k).parent o
    rw [T.iter_occ_of_pos n k hp] at hn
    have hc := atom_comp (T.iter n k).history.rankMap (T.g (n+k)) hn canonical
    rw [T.g_iter] at hc
    exact hc
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hn := (T.iter s k).parent q
    rw [T.iter_occ_of_pos s k hp.symm] at hn
    apply atom_factor (T.iter s k).history.rankMap (T.g (s+k)) hn
    rw [T.g_iter]
    exact canonical

/-- The raw parent keeps its actual atom in the limit history. -/
theorem parent_cocone (n : Nat) (o : T.Occ n) :
    CertificateTransport.Atom (T.g n) ((T.cs n).raw.parent o).atom
      (T.rawL.parent (T.occL n o)).atom := by
  apply T.parent_transport o (T.XY (T.occL n o))
    (by
      change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
      rw [T.snapOcc_pos,T.lsite_occL]
      rfl)
  exact R5StarPointedReindex.atom_reindex_rel (T.lookY _) (T.ltY _) (T.rank_snap _)
    ((T.cs (T.NY (T.occL n o))).raw.parent (T.XY (T.occL n o))).atom
    (T.parent_good (T.lsite (T.occL n o)).2)

/-- Parent directions are fixed by the actual stage inclusions. -/
theorem direction_span {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) :
    ((T.cs s).raw.parent q).direction = ((T.cs n).raw.parent o).direction := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter n k).direction o
    rw [T.iter_occ_of_pos n k hp] at hd
    exact hd
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter s k).direction q
    rw [T.iter_occ_of_pos s k hp.symm] at hd
    exact hd.symm

theorem direction_cocone (n : Nat) (o : T.Occ n) :
    (T.rawL.parent (T.occL n o)).direction = ((T.cs n).raw.parent o).direction := by
  apply T.direction_span o (T.XY (T.occL n o))
  change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
  rw [T.snapOcc_pos,T.lsite_occL]
  rfl

theorem alias_span {n s : Nat} (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) :
    ((T.cs s).raw.sourceAlias q).val = ((T.cs n).raw.sourceAlias o).val := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter n k).alias_eq o
    rw [T.iter_occ_of_pos n k hp] at hd
    exact hd
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hd := (T.iter s k).alias_eq q
    rw [T.iter_occ_of_pos s k hp.symm] at hd
    exact hd.symm

theorem alias_cocone (n : Nat) (o : T.Occ n) :
    (T.rawL.sourceAlias (T.occL n o)).val = ((T.cs n).raw.sourceAlias o).val := by
  apply T.alias_span o (T.XY (T.occL n o))
  change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
  rw [T.snapOcc_pos,T.lsite_occL]
  rfl

theorem parent_occurrence_cocone (n : Nat) (o p : T.Occ n)
    (hp : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p)) :
    (T.rawL.parent (T.occL n o)).atom.ref = .birth (T.LH.rank (T.occL n p)) := by
  have h := (T.parent_cocone n o).1
  rw [hp] at h
  rw [T.rank_occL]
  exact h

/-- A shared occurrence has the same physical position at both stages. -/
theorem pos_of_occL_eq {n s : Nat} {o : T.Occ n} {q : T.Occ s}
    (h : T.occL s q = T.occL n o) : T.pos s q = T.pos n o := by
  have he := congrArg (fun y => (T.LH.placement y).position) h
  simpa only [T.placement_occL,pos] using he

/-- A represented parent decoration factors to its fixed canonical transport. -/
theorem decoration_transport {n s : Nat} (o p : T.Occ n) (q r : T.Occ s)
    (hc : T.pos s q = T.pos n o) (hp : T.pos s r = T.pos n p)
    (oldParent : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p))
    (snapParent : ((T.cs s).raw.parent q).atom.ref = .birth (T.rk s r))
    {finish : (simulator code hcode hseed).State}
    {H : SourceHistory code hcode hseed finish} {child : H.NonseedOccurrence}
    {parentOwner childOwner : Position 2} (decoration : ParentDecoration H child parentOwner childOwner)
    (canonical : CertificateTransport.Decoration (T.g s)
      ((T.cs s).ancestry.represented_parent q r snapParent) decoration) :
    CertificateTransport.Decoration (T.g n)
      ((T.cs n).ancestry.represented_parent o p oldParent) decoration := by
  rcases le_total n s with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have ho := T.iter_occ_of_pos n k hc
    have hpar := T.iter_occ_of_pos n k hp
    cases ho
    cases hpar
    have hnext := (T.iter n k).parent_occurrence o p oldParent
    have hd := (T.iter n k).parent_decoration o p oldParent hnext
    have hcomp := decoration_comp (T.iter n k).history.rankMap (T.g (n+k)) hd canonical
    rw [T.g_iter] at hcomp
    exact hcomp
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have ho := T.iter_occ_of_pos s k hc.symm
    have hpar := T.iter_occ_of_pos s k hp.symm
    cases ho
    cases hpar
    have hnext := (T.iter s k).parent_occurrence q r snapParent
    have hd := (T.iter s k).parent_decoration q r snapParent hnext
    apply decoration_factor (T.iter s k).history.rankMap (T.g (s+k)) hd
    rw [T.g_iter]
    exact canonical

theorem decoration_snapshot (y p : T.LH.NonseedOccurrence)
    (hp : (T.rawL.parent y).atom.ref = .birth (T.LH.rank p)) :
    CertificateTransport.Decoration (T.g (T.NY y))
      ((T.cs (T.NY y)).ancestry.represented_parent (T.XY y) (T.parentOfL y p hp)
        (T.parentOfL_spec y p hp).1)
      (T.ancL.represented_parent y p hp) := by
  exact R5StarHseKeptAncestry.decoration_cast_rel _ _ _ _
    (R5StarPointedReindex.decoration_reindex_rel (T.lookY y) (T.ltY y) (T.rank_snap y)
      _ (T.decoration_good (T.lsite y).2 _))

theorem decoration_cocone (n : Nat) (o p : T.Occ n)
    (oldParent : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p))
    (newParent : (T.rawL.parent (T.occL n o)).atom.ref = .birth (T.LH.rank (T.occL n p))) :
    CertificateTransport.Decoration (T.g n)
      ((T.cs n).ancestry.represented_parent o p oldParent)
      (T.ancL.represented_parent (T.occL n o) (T.occL n p) newParent) := by
  apply T.decoration_transport o p (T.XY (T.occL n o))
    (T.parentOfL (T.occL n o) (T.occL n p) newParent) _ _ oldParent
    (T.parentOfL_spec (T.occL n o) (T.occL n p) newParent).1 _
    (T.decoration_snapshot (T.occL n o) (T.occL n p) newParent)
  · change T.pos _ (T.snapOcc (T.lsite (T.occL n o)).2) = _
    rw [T.snapOcc_pos,T.lsite_occL]
    rfl
  · exact T.pos_of_occL_eq (T.parentOfL_spec (T.occL n o) (T.occL n p) newParent).2.symm

/-- The canonical limit material is related to the exact chosen snapshot. -/
theorem entryMaterialL_rel (y : T.LH.NonseedOccurrence) {target : Stage code}
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target) :
    CertificateTransport.Material (T.g (T.NY y)) (T.occL (T.NY y))
      ((T.cs (T.NY y)).materials.material (T.XY y) target ht) (T.entryMaterialL y ht) := by
  refine ⟨rfl,needs_reindex _ _,?_⟩
  intro oldIndex newIndex heq
  have e : Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) newIndex = oldIndex :=
    Fin.ext heq
  subst e
  apply (realized_castNeed _ _ _).mpr
  let m := (T.cs (T.NY y)).materials.material (T.XY y) target ht
  let r := m.recipe (Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) newIndex)
  let rr := m.realized (Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) newIndex)
  unfold CertificateTransport.Realized
  refine ⟨?_,?_,?_,?_⟩
  · change (match r.writer,(Recipe.reindex (T.g (T.NY y)) r).writer with
      | none,none => True | some a,some b => SourceTransport.Source _ a b | _,_ => False)
    rw [Recipe.writer_reindex]
    cases r.writer with
    | none => trivial
    | some src => exact source_reindex _ src
  · change List.Forall₂ (SourceTransport.Source _) r.auxiliary
      (Recipe.reindex (T.g (T.NY y)) r).auxiliary
    rw [Recipe.auxiliary_reindex]
    exact forall₂_map _ _
  · intro oldSource oldWriter newSource newWriter
    have e : r.writer.get (writer_isSome newWriter) = oldSource :=
      Option.some.inj ((Option.some_get _).trans oldWriter)
    apply registered_heq e _ _ (writer_heq rr _ _ e) _
    refine ⟨rfl,?_,?_⟩
    · exact (congrArg (fun z => SourceTransport.Source (T.g (T.NY y))
        (r.writer.get (writer_isSome newWriter)) z) (writer_get_eq newWriter)).mp
        (source_reindex _ _)
    · exact R5StarHseKeptAncestry.decoration_cast_rel _ _ _ _
        (R5StarPointedReindex.decoration_reindex_rel _ _ _ _ _)
  · intro oldSource oldMember
    have newMember : AuthSource.reindex (T.g (T.NY y)) oldSource ∈
        (Recipe.reindex (T.g (T.NY y)) r).auxiliary := by
      rw [Recipe.auxiliary_reindex]
      exact List.mem_map_of_mem oldMember
    refine ⟨AuthSource.reindex (T.g (T.NY y)) oldSource,newMember,?_⟩
    have e : choose (aux_exists newMember) = oldSource :=
      auxiliary_subsingleton r _ (choose_spec (aux_exists newMember)).1 _ oldMember
    apply registered_heq e _ _ (aux_heq rr _ _ e) _
    refine ⟨rfl,?_,?_⟩
    · exact (congrArg (fun z => SourceTransport.Source (T.g (T.NY y))
        (choose (aux_exists newMember)) z) (choose_spec (aux_exists newMember)).2).mp
        (source_reindex _ _)
    · exact R5StarHseKeptAncestry.decoration_cast_rel _ _ _ _
        (R5StarPointedReindex.decoration_reindex_rel _ _ _ _ _)

theorem materialsL_eq (y : T.LH.NonseedOccurrence) (target : Stage code)
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target)
    (htL : stage (T.ancL.registration y).source = some (Stage.reindex (T.g (T.NY y)) target)) :
    T.materialsL.material y (Stage.reindex (T.g (T.NY y)) target) htL = T.entryMaterialL y ht := by
  unfold materialsL
  dsimp only [id]
  rw [option_rec_eq_some _ ht,eq_rec_prop_apply]
  rfl

theorem materialsL_rel (y : T.LH.NonseedOccurrence) (target : Stage code)
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target) (targetL : Stage code)
    (htL : stage (T.ancL.registration y).source = some targetL) :
    CertificateTransport.Material (T.g (T.NY y)) (T.occL (T.NY y))
      ((T.cs (T.NY y)).materials.material (T.XY y) target ht)
      (T.materialsL.material y targetL htL) := by
  have htarget : Stage.reindex (T.g (T.NY y)) target = targetL := by
    have h := htL
    change stage (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))) = _ at h
    rw [stage_reindex,ht] at h
    exact Option.some.inj h
  subst targetL
  rw [T.materialsL_eq y target ht htL]
  exact T.entryMaterialL_rel y ht

/-- Stage presence is kept when its actual record is read at its snapshot. -/
theorem snapshot_stage_isSome (n : Nat) (o : T.Occ n) {target : Stage code}
    (ht : stage (T.reg n o) = some target) :
    (stage (T.reg (T.NY (T.occL n o)) (T.XY (T.occL n o)))).isSome := by
  have h := stage_isSome_transport (T.source_cocone n o)
  change (stage (AuthSource.reindex (T.g (T.NY (T.occL n o)))
    (T.reg _ (T.XY (T.occL n o))))).isSome = _ at h
  rw [stage_reindex,ht] at h
  cases hs : stage (T.reg (T.NY (T.occL n o)) (T.XY (T.occL n o))) with
  | none => rw [hs] at h; cases h
  | some _ => rfl

/-- Forward transport uses the actual iterated embedding and its chosen material. -/
theorem material_forward_span {n s : Nat} (hle : n ≤ s) (o : T.Occ n) (q : T.Occ s)
    (hp : T.pos s q = T.pos n o) (target : Stage code)
    (ht : stage (T.reg n o) = some target) (targetS : Stage code)
    (hs : stage (T.reg s q) = some targetS)
    {y : T.LH.NonseedOccurrence} {targetL : Stage code} (mL : EntryMaterial T.ancL y targetL)
    (canonical : CertificateTransport.Material (T.g s) (T.occL s)
      ((T.cs s).materials.material q targetS hs) mL) :
    CertificateTransport.Material (T.g n) (T.occL n)
      ((T.cs n).materials.material o target ht) mL := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hq := T.iter_occ_of_pos n k hp
  cases hq
  obtain ⟨midTarget,hmid,leading⟩ := (T.iter n k).material o target ht
  have he : midTarget = targetS := Option.some.inj (hmid.symm.trans hs)
  cases he
  have hc := material_comp (T.iter n k).history.rankMap (T.g (n+k))
    (T.iter n k).occurrence (T.occL (n+k)) leading canonical
  have hoc : T.occL (n+k) ∘ (T.iter n k).occurrence = T.occL n :=
    funext (T.occL_iter n k)
  rw [T.g_iter,hoc] at hc
  exact hc

theorem entryMaterialL_writer (y : T.LH.NonseedOccurrence) {target : Stage code}
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target)
    (i : Fin (needs hcode hseed target).length)
    (j : Fin (needs hcode hseed (Stage.reindex (T.g (T.NY y)) target)).length)
    (hij : j.val = i.val) :
    ((T.entryMaterialL y ht).recipe j).writer =
      (((T.cs (T.NY y)).materials.material (T.XY y) target ht).recipe i).writer.map
        (AuthSource.reindex (T.g (T.NY y))) := by
  have he : Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) j = i := Fin.ext hij
  cases he
  change (castNeed _ (Recipe.reindex _ _)).writer = _
  rw [writer_castNeed,Recipe.writer_reindex]

theorem entryMaterialL_auxiliary (y : T.LH.NonseedOccurrence) {target : Stage code}
    (ht : stage (T.reg (T.NY y) (T.XY y)) = some target)
    (i : Fin (needs hcode hseed target).length)
    (j : Fin (needs hcode hseed (Stage.reindex (T.g (T.NY y)) target)).length)
    (hij : j.val = i.val) :
    ((T.entryMaterialL y ht).recipe j).auxiliary =
      (((T.cs (T.NY y)).materials.material (T.XY y) target ht).recipe i).auxiliary.map
        (AuthSource.reindex (T.g (T.NY y))) := by
  have he : Fin.cast (congrArg List.length (needs_reindex (T.g (T.NY y)) target)) j = i := Fin.ext hij
  cases he
  change (castNeed _ (Recipe.reindex _ _)).auxiliary = _
  rw [auxiliary_castNeed,Recipe.auxiliary_reindex]

/-- A later stage factors to the snapshot's actual chosen limit material. -/
theorem material_reverse_span (n : Nat) (o : T.Occ n) (target : Stage code)
    (ht : stage (T.reg n o) = some target) (snapshot : Stage code)
    (hs : stage (T.reg (T.NY (T.occL n o)) (T.XY (T.occL n o))) = some snapshot)
    (hle : T.NY (T.occL n o) ≤ n) :
    CertificateTransport.Material (T.g n) (T.occL n)
      ((T.cs n).materials.material o target ht) (T.entryMaterialL (T.occL n o) hs) := by
  generalize hy : T.occL n o = y at hs hle ⊢
  have hp : T.pos (T.NY y) (T.XY y) = T.pos n o := by
    change T.pos _ (T.snapOcc (T.lsite y).2) = _
    rw [T.snapOcc_pos,← hy,T.lsite_occL]
    rfl
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
  subst n
  have ho := T.iter_occ_of_pos (T.NY y) k hp.symm
  cases ho
  obtain ⟨nextTarget,hnext,leading⟩ := (T.iter (T.NY y) k).material (T.XY y) snapshot hs
  have he : nextTarget = target := Option.some.inj (hnext.symm.trans ht)
  cases he
  refine material_factor (T.iter (T.NY y) k).history.rankMap (T.g (T.NY y+k))
    (T.iter (T.NY y) k).occurrence (T.occL (T.NY y)) (T.occL (T.NY y+k))
    (fun x => (T.occL_iter _ _ x).symm) ?_ ?_ leading ?_
  · intro i j hij
    rw [T.g_iter]
    exact T.entryMaterialL_writer y hs i j hij
  · intro i j hij
    rw [T.g_iter]
    exact T.entryMaterialL_auxiliary y hs i j hij
  · rw [T.g_iter]
    exact T.entryMaterialL_rel y hs

/-- Every stage's actual material reaches the limit's chosen snapshot material. -/
theorem material_cocone (n : Nat) (o : T.Occ n) (target : Stage code)
    (ht : stage (T.reg n o) = some target) :
    ∃ (targetL : Stage code)
      (htL : stage (T.ancL.registration (T.occL n o)).source = some targetL),
      CertificateTransport.Material (T.g n) (T.occL n)
        ((T.cs n).materials.material o target ht)
        (T.materialsL.material (T.occL n o) targetL htL) := by
  let y := T.occL n o
  let snapshot := (stage (T.reg (T.NY y) (T.XY y))).get (T.snapshot_stage_isSome n o ht)
  have hs : stage (T.reg (T.NY y) (T.XY y)) = some snapshot := (Option.some_get _).symm
  have hl : stage (T.ancL.registration y).source = some (Stage.reindex (T.g (T.NY y)) snapshot) := by
    change stage (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))) = _
    rw [stage_reindex,hs]
    rfl
  refine ⟨Stage.reindex (T.g (T.NY y)) snapshot,hl,?_⟩
  rw [T.materialsL_eq y snapshot hs hl]
  rcases le_total n (T.NY y) with h | h
  · apply T.material_forward_span h o (T.XY y) _ target ht snapshot hs
      (T.entryMaterialL y hs) (T.entryMaterialL_rel y hs)
    change T.pos _ (T.snapOcc (T.lsite y).2) = _
    rw [T.snapOcc_pos]
    change (T.lsite (T.occL n o)).1 = _
    rw [T.lsite_occL]
    rfl
  · exact T.material_reverse_span n o target ht snapshot hs h

/-- The tower limit retains every actual stage certificate and chosen dependency. -/
def embeddingL (clean : CleanAndRootOwnership code hcode hseed) (n : Nat) :
    LineageEmb (T.cs n) (T.lineageL clean) where
  history := T.historyEmb n
  occurrence := T.occL n
  rank_eq := T.rank_occL n
  node_eq := T.placement_occL n
  alias_eq := T.alias_cocone n
  source := T.source_cocone n
  parent := T.parent_cocone n
  direction := T.direction_cocone n
  parent_occurrence := T.parent_occurrence_cocone n
  parent_decoration := T.decoration_cocone n
  material := T.material_cocone n

end TowerData
/-- The existing clean/root producer suffices for coherent certified tower closure. -/
theorem coherent_tower (clean : CleanAndRootOwnership code hcode hseed) :
    R5StarSemantics.CertifiedSteps.Tower (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  intro alpha run source chain certificates embeddings finish hfinish
  let T : TowerData code hcode hseed :=
    ⟨alpha,run,source,chain,certificates,embeddings,finish,hfinish⟩
  exact ⟨T.lineageL clean,fun n => ⟨T.embeddingL clean n⟩⟩

end
end Tile.Section4.Round3.R5StarTowerSites

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms atom_factor
open Tile.Section4.Round3.R5StarTowerSites in
#print axioms commit_factor
open Tile.Section4.Round3.R5StarTowerSites in
#print axioms decoration_factor
open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.source_cocone
open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.parent_cocone
open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.direction_cocone

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.decoration_cocone

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.entryMaterialL_rel

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.materialsL_rel

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.material_forward_span

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms realized_factor

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.material_reverse_span

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.embeddingL
open Tile.Section4.Round3.R5StarTowerSites in
#print axioms coherent_tower
open Tile.Section4.Round3.R5StarTowerSites in
#check @coherent_tower
