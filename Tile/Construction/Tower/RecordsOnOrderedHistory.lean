/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.RecordChainFacts

/-! Records on an ordered target history (the source analysis §5.3 and §6, the structural
wrapper `recordsOnOrderedHistory`).

Given the old certificate `c`, a target history `J` with a lookup embedding
`h`, and an old-occurrence map `io` with ranks `h.rankMap`, the same
placements and the old order, the records of `J` are glued from the chain of
finite prefix certificates: the record of the event of rank `m` is the
identity pullback of the record at index `m` of the `(m+1)`th prefix
(`glueSrc`); the sources agree across prefixes (`source_stable`), so the
family is coherent. The embedding of `c` is field by field the composite of
the copy relations at the old images (`chain_oldFacts`, at `h.rankMap`) and
the gluing relations (at `id`). The only open premise is `FrozenFiniteBirth`;
no `BirthAuthentication` record is used. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.RecordsOnOrderedHistory
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.RecordReindex
open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.PullbackMaterials
open Tile.Construction.Tower.FrozenBirthContract Tile.Construction.Tower.RecordChain
open Tile.Construction.Tower.RecordChainFacts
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

/-! ## Occurrence-map congruence of the material relation -/

section Congr
variable {X Y : (simulator code hcode hseed).State}
  {H : SourceHistory code hcode hseed X} {H' : SourceHistory code hcode hseed Y}
  {raw : RawSkeleton H} {raw' : RawSkeleton H'}
  {anc : AuthenticatedAncestry raw} {anc' : AuthenticatedAncestry raw'}
  {f : ℕ → ℕ} {occ1 occ2 : H.NonseedOccurrence → H'.NonseedOccurrence}

theorem registered_congr {entry : H.NonseedOccurrence} {entry' : H'.NonseedOccurrence}
    {own own' : Position 2} {s s' : AuthSource code hcode hseed}
    {b : SourceMaterial.RegisteredEarlier anc entry own s}
    {a : SourceMaterial.RegisteredEarlier anc' entry' own' s'}
    (hw : occ1 b.occurrence = occ2 b.occurrence)
    (h : CertificateTransport.Registered f occ1 b a) : CertificateTransport.Registered f occ2 b a :=
  ⟨h.1.trans hw,h.2.1,h.2.2⟩

theorem realized_congr {entry : H.NonseedOccurrence} {entry' : H'.NonseedOccurrence}
    {own own' : Position 2} {TT TT' : SourceMaterial.Stage code}
    {need need' : SourceMaterial.Need}
    {r : SourceMaterial.Recipe code hcode hseed TT need}
    {r' : SourceMaterial.Recipe code hcode hseed TT' need'}
    {b : SourceMaterial.Realized anc entry own r} {a : SourceMaterial.Realized anc' entry' own' r'}
    (hocc : ∀ w, H.rank w < H.rank entry → occ1 w = occ2 w)
    (h : CertificateTransport.Realized f occ1 b a) : CertificateTransport.Realized f occ2 b a := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨h1,h2,?_,?_⟩
  · intro os ow ns nw
    exact registered_congr (hocc _ (b.writer os ow).earlier) (h3 os ow ns nw)
  · intro os om
    obtain ⟨ns,nm,hr⟩ := h4 os om
    exact ⟨ns,nm,registered_congr (hocc _ (b.auxiliary os om).earlier) hr⟩

theorem material_congr {child : H.NonseedOccurrence} {child' : H'.NonseedOccurrence}
    {TT TT' : SourceMaterial.Stage code}
    {m : SourceMaterial.EntryMaterial anc child TT} {n :
                                                        SourceMaterial.EntryMaterial anc' child'
                                                        TT'}
    (hocc : ∀ w, H.rank w ≤ H.rank child → occ1 w = occ2 w)
    (h : CertificateTransport.Material f occ1 m n) : CertificateTransport.Material f occ2 m n := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h1.trans (hocc _ m.at_or_before),h2,?_⟩
  intro i j hij
  exact realized_congr (fun w hw => hocc w (le_trans (Nat.le_of_lt hw) m.at_or_before))
    (h3 i j hij)

end Congr

/-! ## Gluing the chain on the target history -/

section Glue
variable (clean : CleanAndRootOwnership code hcode hseed)
  (birth : FrozenFiniteBirth code hcode hseed clean)
  {G X : (simulator code hcode hseed).State} {c : SourceCertificate code hcode hseed G}
  (T : OrderedTarget code hcode hseed c X)

theorem glue_len (y : T.J.NonseedOccurrence) :
    T.J.rank y < (chain clean birth T (T.J.rank y + 1)).L.length := by
  rw [on_track clean birth T (T.J.rank y + 1)
    (fun i hi => exists_rank_of_le T.J (Nat.le_of_lt_succ hi))]
  exact Nat.lt_succ_self _

/-- The record source of the event `y`: index `rank y` of the `(rank y + 1)`th prefix. -/
def glueSrc (y : T.J.NonseedOccurrence) : Src T.J y where
  st := (chain clean birth T (T.J.rank y + 1)).X
  Q := (chain clean birth T (T.J.rank y + 1)).cert clean
  x := (⟨T.J.rank y,glue_len clean birth T y⟩ : Fin (chain clean birth T (T.J.rank y + 1)).L.length)
  rk := id
  hlook n hn := (lookup_chain clean birth T _ n
    (lt_of_le_of_lt hn (glue_len clean birth T y))).symm
  hlt _ _ _ _ h := h
  hrank := rfl

theorem chain_src_congr {a b : ℕ} (e : a = b) (ha : a < (chain clean birth T (a+1)).L.length)
    (hb : b < (chain clean birth T (b+1)).L.length) :
    ((chain clean birth T (a+1)).anc.registration ⟨a,ha⟩).source =
      ((chain clean birth T (b+1)).anc.registration ⟨b,hb⟩).source := by
  subst e
  rfl

theorem glueCoherent : Coherent (glueSrc clean birth T) := by
  intro y q z hq hz
  change (q : Fin (chain clean birth T (T.J.rank y + 1)).L.length).val ≤ T.J.rank y at hq
  change T.J.rank z = (q : Fin (chain clean birth T (T.J.rank y + 1)).L.length).val at hz
  change AuthSource.reindex id
      ((chain clean birth T (T.J.rank z + 1)).anc.registration
        ⟨T.J.rank z,glue_len clean birth T z⟩).source =
    AuthSource.reindex id ((chain clean birth T (T.J.rank y + 1)).anc.registration q).source
  congr 1
  obtain ⟨hq',hs⟩ := source_stable clean birth T (T.J.rank y + 1) q.val q.isLt
  exact (chain_src_congr clean birth T hz _ hq').trans hs.symm

theorem glueSrc_x_val (y : T.J.NonseedOccurrence) :
    ((glueSrc clean birth T y).x : Fin (chain clean birth T (T.J.rank y + 1)).L.length).val =
      T.J.rank y := by
  dsimp only [glueSrc]

theorem oldFacts_at (o : c.history.NonseedOccurrence) (a : ℕ)
    (ha : a = T.h.rankMap (c.history.rank o)) (h : a < (chain clean birth T (a+1)).L.length) :
    OldFacts T (chain clean birth T (a+1)) ⟨a,h⟩ o := by
  subst ha
  exact chain_oldFacts clean birth T o h

/-- The glued certificate of `J`. -/
def glued : SourceCertificate code hcode hseed X :=
  packSource clean T.J (rawG (glueSrc clean birth T))
    (ancG (glueSrc clean birth T) (glueCoherent clean birth T))
    (materialsG (glueSrc clean birth T) (glueCoherent clean birth T))

theorem glued_source (o : c.history.NonseedOccurrence) :
    ((glued clean birth T).ancestry.registration (T.io o)).source =
      AuthSource.reindex T.h.rankMap (c.ancestry.registration o).source := by
  have hf := oldFacts_at clean birth T o (T.J.rank (T.io o)) (T.hrank o)
    (glue_len clean birth T (T.io o))
  change AuthSource.reindex id ((chain clean birth T (T.J.rank (T.io o) + 1)).anc.registration
    ⟨T.J.rank (T.io o),glue_len clean birth T (T.io o)⟩).source = _
  rw [hf.2.1]
  exact authSource_reindex_id _

theorem rankMap_le (o w : c.history.NonseedOccurrence) (hw : c.history.rank w ≤ c.history.rank o) :
    T.h.rankMap (c.history.rank w) ≤ T.h.rankMap (c.history.rank o) := by
  rcases Nat.lt_or_eq_of_le hw with hw | hw
  · exact (rk_strict T o _ _ (Nat.le_of_lt hw) (le_refl _) hw).le
  · rw [hw]

/-- The embedding of the old certificate into the glued certificate. -/
def gluedEmbedding : SourceEmbedding c (glued clean birth T) where
  history := T.h
  occurrence := T.io
  rank_eq := T.hrank
  node_eq := T.hnode
  alias_eq o := by
    have hf := oldFacts_at clean birth T o (T.J.rank (T.io o)) (T.hrank o)
      (glue_len clean birth T (T.io o))
    exact hf.1
  source o := by
    rw [glued_source clean birth T o]
    exact source_reindex _ _
  parent o := by
    have hf := oldFacts_at clean birth T o (T.J.rank (T.io o)) (T.hrank o)
      (glue_len clean birth T (T.io o))
    exact Tile.Construction.Tower.LineageTransport.atom_comp T.h.rankMap id hf.2.2.1
      (parent_rel (glueSrc clean birth T) (T.io o))
  direction o := by
    have hf := oldFacts_at clean birth T o (T.J.rank (T.io o)) (T.hrank o)
      (glue_len clean birth T (T.io o))
    exact hf.2.2.2.1
  parent_occurrence o q hq := by
    have hf := oldFacts_at clean birth T o (T.J.rank (T.io o)) (T.hrank o)
      (glue_len clean birth T (T.io o))
    have hA := hf.2.2.1.1
    change ((chain clean birth T (T.J.rank (T.io o) + 1)).raw.parent
      ⟨T.J.rank (T.io o),glue_len clean birth T (T.io o)⟩).atom.ref.reindex id =
        .birth (T.J.rank (T.io q))
    rw [hA,hq,T.hrank]
    rfl
  parent_decoration o q hq hq' := by
    have hf := oldFacts_at clean birth T o (T.J.rank (T.io o)) (T.hrank o)
      (glue_len clean birth T (T.io o))
    obtain ⟨q',_,hq'',hd⟩ := hf.2.2.2.2.1 q hq
    exact Tile.Construction.Tower.LineageTransport.decoration_comp T.h.rankMap id hd
      (parentDecoration_rel (glueSrc clean birth T) (glueCoherent clean birth T) (T.io o) (T.io q)
        q' hq'' hq')
  material o TT hT := by
    have hf := oldFacts_at clean birth T o (T.J.rank (T.io o)) (T.hrank o)
      (glue_len clean birth T (T.io o))
    obtain ⟨occ,hocc,TT',hT',hM⟩ := hf.2.2.2.2.2 TT hT
    have hT'' := stage_some (glueSrc clean birth T) (glueCoherent clean birth T) (T.io o) hT'
    refine ⟨_,hT'',?_⟩
    have hM2 := material_rel (glueSrc clean birth T) (glueCoherent clean birth T) (T.io o) TT' hT'
      _ hT''
    have hC := Tile.Construction.Tower.LineageTransport.material_comp T.h.rankMap id occ
      (glueSrc clean birth T (T.io o)).toB hM hM2
    apply material_congr _ hC
    intro w hw
    apply Tile.Construction.Tower.KeptHistory.rank_injective'
    have hgood : (glueSrc clean birth T (T.io o)).Good
        ((glueSrc clean birth T (T.io o)).Q.history.rank (occ w)) := by
      change (occ w).val ≤ T.J.rank (T.io o)
      rw [hocc w hw,T.hrank]
      exact rankMap_le T o w hw
    change T.J.rank ((glueSrc clean birth T (T.io o)).toB (occ w)) = T.J.rank (T.io w)
    rw [(glueSrc clean birth T (T.io o)).toB_rank hgood,T.hrank]
    exact hocc w hw

end Glue

/-- the source analysis §5.3, `recordsOnOrderedHistory`: records on a physical ordered
target history extending the given certificate, from the frozen one-birth export. -/
theorem recordsOnOrderedHistory (clean : CleanAndRootOwnership code hcode hseed)
    (birth : FrozenFiniteBirth code hcode hseed clean)
    {G X : (simulator code hcode hseed).State} (c : SourceCertificate code hcode hseed G)
    (J : SourceHistory code hcode hseed X)
    (h : c.history.Embedding J)
    (io : c.history.NonseedOccurrence → J.NonseedOccurrence)
    (hrank : ∀ o, J.rank (io o) = h.rankMap (c.history.rank o))
    (hnode : ∀ o, J.placement (io o) = c.history.placement o)
    (horder : ∀ a b, c.history.rank a < c.history.rank b →
      J.rank (io a) < J.rank (io b)) :
    ∃ (raw : RawSkeleton J) (anc : AuthenticatedAncestry raw)
      (mat : SourceMaterial.AuthenticatedMaterials anc),
      ∃ e : SourceEmbedding c (packSource clean J raw anc mat),
        e.history.rankMap = h.rankMap ∧
        (∀ o, e.occurrence o = io o) ∧
        (∀ o, (anc.registration (io o)).source =
          AuthSource.reindex h.rankMap (c.ancestry.registration o).source) := by
  let T : OrderedTarget code hcode hseed c X := ⟨J,h,io,hrank,hnode,horder⟩
  exact ⟨_,_,_,gluedEmbedding clean birth T,rfl,fun _ => rfl,glued_source clean birth T⟩

end

#print axioms material_congr
#print axioms glueCoherent
#print axioms glued
#print axioms gluedEmbedding
#print axioms recordsOnOrderedHistory

end Tile.Construction.Tower.RecordsOnOrderedHistory
