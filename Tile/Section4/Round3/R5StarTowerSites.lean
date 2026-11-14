/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarLineageTransport
import Tile.Section4.Round3.R5StarContextUnique
import Tile.Section4.Round3.R5StarKeptHistory
import Tile.Section4.Round3.R5StarOwnerTransport
import Tile.Section4.Round3.R5StarRootOwnership

/-! Sites of a coherent lineage tower (`docs/r5-m3-tower-limit-proof.md` §2).

A tower is an omega target run, a finite block chain of simulator states, a
lineage certificate at every boundary and the supplied adjacent embeddings.
Every stage occurrence sits at a nonseed physical site; one site carries one
occurrence per stage, and the supplied embeddings keep the site. The owner of
a site is stage-independent. Under the registration envelope every owner has
finitely many sites. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTowerSites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource R5StarLineageTransport
open Classical
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The data quantified by `CertifiedSteps.Tower` for the lineage certificate. -/
structure TowerData (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  alpha : (code.system hcode).State
  run : (code.system hcode).OmegaSequence alpha
  source : (simulator code hcode hseed).State
  chain : (simulator code hcode hseed).FiniteBlockChain source
  cs : ∀ n, LineageCertificate code hcode hseed (chain.boundary n) (run.state n)
  es : ∀ n, LineageEmb (cs n) (cs (n+1))
  finish : (simulator code hcode hseed).State
  hfinish : finish.1 = chain.limitRaw

/-- Every actual occurrence sits at a nonseed site. -/
theorem history_nonseed {X : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed X) (o : history.NonseedOccurrence) :
    (simulator code hcode hseed).seed (history.placement o).position = none := by
  cases history with
  | finite placements run =>
    cases h : (simulator code hcode hseed).seed (placements.get o).position with
    | none => exact h
    | some t =>
      exfalso
      have hs : (simulator code hcode hseed).seedState.1 (placements.get o).position = some t := by
        rw [seedState_raw]; exact h
      exact run.position_ne_of_start_value _ hs (List.get_mem placements o) rfl
  | omega source trace finish_eq =>
    change Nat at o
    cases h : (simulator code hcode hseed).seed (trace.placement o).position with
    | none => exact h
    | some t =>
      exfalso
      have hs : (simulator code hcode hseed).seedState.1 (trace.placement o).position = some t := by
        rw [seedState_raw]; exact h
      have hmem : trace.placement o ∈ trace.prefixPlacements (o+1) := by
        unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
        exact List.mem_ofFn.mpr ⟨⟨o,Nat.lt_succ_self o⟩,rfl⟩
      exact (trace.prefixRun (o+1)).position_ne_of_start_value _ hs hmem rfl

namespace TowerData
variable (T : TowerData code hcode hseed)

/-- The supplied adjacent embedding, as a source embedding. -/
def emb (n : ℕ) :
    SourceEmbedding (T.cs n).toSourceCertificate (T.cs (n+1)).toSourceCertificate := T.es n

/-- The composite of `k` supplied embeddings from stage `n`. -/
def iter (n : ℕ) : (k : ℕ) →
    SourceEmbedding (T.cs n).toSourceCertificate (T.cs (n+k)).toSourceCertificate
  | 0 => sourceEmbeddingIdentity _
  | k+1 => sourceEmbeddingComposition (iter n k) (T.emb (n+k))

abbrev Occ (n : ℕ) : Type := (T.cs n).history.NonseedOccurrence

/-- The physical site of a stage occurrence. -/
def pos (n : ℕ) (o : T.Occ n) : Position 3 := ((T.cs n).history.placement o).position

/-- The registered source record of a stage occurrence. -/
def reg (n : ℕ) (o : T.Occ n) : AuthSource code hcode hseed :=
  ((T.cs n).ancestry.registration o).source

theorem iter_zero (n : ℕ) : T.iter n 0 = sourceEmbeddingIdentity _ := rfl

theorem iter_succ (n k : ℕ) :
    T.iter n (k+1) = sourceEmbeddingComposition (T.iter n k) (T.emb (n+k)) := rfl

theorem iter_occ_succ (n k : ℕ) (o : T.Occ n) :
    (T.iter n (k+1)).occurrence o = (T.emb (n+k)).occurrence ((T.iter n k).occurrence o) := rfl

theorem iter_rank_succ (n k : ℕ) :
    (T.iter n (k+1)).history.rankMap =
      (T.emb (n+k)).history.rankMap ∘ (T.iter n k).history.rankMap := rfl

theorem iter_rank_zero (n : ℕ) : (T.iter n 0).history.rankMap = id := rfl

theorem iter_occ_zero (n : ℕ) (o : T.Occ n) : (T.iter n 0).occurrence o = o := rfl

theorem iter_node (n k : ℕ) (o : T.Occ n) :
    (T.cs (n+k)).history.placement ((T.iter n k).occurrence o) = (T.cs n).history.placement o :=
  (T.iter n k).node_eq o

theorem iter_pos (n k : ℕ) (o : T.Occ n) :
    T.pos (n+k) ((T.iter n k).occurrence o) = T.pos n o := by
  unfold pos; rw [T.iter_node]

theorem emb_pos (n : ℕ) (o : T.Occ n) : T.pos (n+1) ((T.emb n).occurrence o) = T.pos n o := by
  unfold pos; rw [(T.emb n).node_eq]

theorem occ_eq {n : ℕ} {o o' : T.Occ n} (h : T.pos n o = T.pos n o') : o = o' :=
  R5StarContextUnique.occurrence_eq_of_position _ h

theorem boundary_mono {n m : ℕ} (h : n ≤ m) :
    Configuration.IsSubconfiguration (T.chain.boundary n).1 (T.chain.boundary m).1 :=
  T.chain.toOmegaChain.mono h

theorem boundary_le_finish (n : ℕ) :
    Configuration.IsSubconfiguration (T.chain.boundary n).1 T.finish.1 := by
  rw [T.hfinish]
  exact T.chain.toOmegaChain.stage_le_limit n

theorem occ_present (n : ℕ) (o : T.Occ n) :
    (T.chain.boundary n).1 (T.pos n o) = some ((T.cs n).history.placement o).tile :=
  SourceHistory.nodeAtFinal _ o

theorem occ_final (n : ℕ) (o : T.Occ n) :
    T.finish.1 (T.pos n o) = some ((T.cs n).history.placement o).tile :=
  T.boundary_le_finish n _ _ (T.occ_present n o)

theorem occ_nonseed (n : ℕ) (o : T.Occ n) :
    (simulator code hcode hseed).seed (T.pos n o) = none :=
  history_nonseed _ o

/-- A site present at a stage, off the seed, carries an occurrence there. -/
theorem exists_occ (n : ℕ) {p : Position 3} {t : TileType 3 (GluePort String)}
    (hp : (T.chain.boundary n).1 p = some t)
    (hs : (simulator code hcode hseed).seed p = none) : ∃ o : T.Occ n, T.pos n o = p := by
  rcases R5StarKeptHistory.seed_or_occurrence (T.cs n).history hp with h | ⟨o,ho,-⟩
  · rw [hs] at h; cases h
  · exact ⟨o,ho⟩

/-- The occurrence of one site at a later stage is the composite image. -/
theorem iter_occ_of_pos (n k : ℕ) {o : T.Occ n} {o' : T.Occ (n+k)}
    (h : T.pos (n+k) o' = T.pos n o) : (T.iter n k).occurrence o = o' :=
  T.occ_eq ((T.iter_pos n k o).trans h.symm)

/-- A site occupied at a stage is occupied at every later stage, by the image. -/
theorem exists_later (n m : ℕ) (h : n ≤ m) (o : T.Occ n) : ∃ o' : T.Occ m, T.pos m o' = T.pos n o := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(T.iter n k).occurrence o,T.iter_pos n k o⟩

/-! ## Sites -/

/-- A site occupied by some stage occurrence. -/
def Present (p : Position 3) : Prop := ∃ n, ∃ o : T.Occ n, T.pos n o = p

/-- The first stage at which a present site is occupied (0 off the sites). -/
def birth (p : Position 3) : ℕ :=
  if h : T.Present p then Nat.find h else 0

theorem birth_spec {p : Position 3} (h : T.Present p) :
    ∃ o : T.Occ (T.birth p), T.pos (T.birth p) o = p := by
  unfold birth; rw [dif_pos h]; exact Nat.find_spec h

theorem birth_le {p : Position 3} {n : ℕ} (o : T.Occ n) (h : T.pos n o = p) : T.birth p ≤ n := by
  have hp : T.Present p := ⟨n,o,h⟩
  unfold birth; rw [dif_pos hp]; exact Nat.find_min' hp ⟨o,h⟩

/-- The occurrence at a present site in its birth stage. -/
def birthOcc {p : Position 3} (h : T.Present p) : T.Occ (T.birth p) :=
  Classical.choose (T.birth_spec h)

theorem birthOcc_pos {p : Position 3} (h : T.Present p) : T.pos (T.birth p) (T.birthOcc h) = p :=
  Classical.choose_spec (T.birth_spec h)

theorem present_pos (n : ℕ) (o : T.Occ n) : T.Present (T.pos n o) := ⟨n,o,rfl⟩

/-- A present site is occupied at stage `n` exactly from its birth stage on. -/
theorem exists_at {p : Position 3} (h : T.Present p) {n : ℕ} (hn : T.birth p ≤ n) :
    ∃ o : T.Occ n, T.pos n o = p := by
  obtain ⟨o',ho'⟩ := T.exists_later _ n hn (T.birthOcc h)
  exact ⟨o',ho'.trans (T.birthOcc_pos h)⟩

/-- The occurrence at a present site at a stage not before its birth. -/
def occAt {p : Position 3} (h : T.Present p) {n : ℕ} (hn : T.birth p ≤ n) : T.Occ n :=
  Classical.choose (T.exists_at h hn)

theorem occAt_pos {p : Position 3} (h : T.Present p) {n : ℕ} (hn : T.birth p ≤ n) :
    T.pos n (T.occAt h hn) = p :=
  Classical.choose_spec (T.exists_at h hn)

theorem occAt_eq {p : Position 3} (h : T.Present p) {n : ℕ} (hn : T.birth p ≤ n) (o : T.Occ n)
    (ho : T.pos n o = p) : T.occAt h hn = o :=
  T.occ_eq ((T.occAt_pos h hn).trans ho.symm)

/-! ## Source records along the tower -/

theorem source_iter (n k : ℕ) (o : T.Occ n) :
    SourceTransport.Source (T.iter n k).history.rankMap (T.reg n o)
      (T.reg (n+k) ((T.iter n k).occurrence o)) :=
  (T.iter n k).source o

/-- Records of one site at two stages: the later is a transport of the earlier. -/
theorem source_of_pos {n m : ℕ} (h : n ≤ m) (o : T.Occ n) (o' : T.Occ m)
    (hp : T.pos m o' = T.pos n o) :
    ∃ f : ℕ → ℕ, SourceTransport.Source f (T.reg n o) (T.reg m o') := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(T.iter n k).history.rankMap,?_⟩
  rw [← T.iter_occ_of_pos n k hp]
  exact T.source_iter n k o

/-- A site's owner, read at any stage. -/
theorem owner_of_pos {n m : ℕ} (o : T.Occ n) (o' : T.Occ m) (hp : T.pos m o' = T.pos n o) :
    (T.reg m o').owner = (T.reg n o).owner := by
  rcases le_total n m with h | h
  · obtain ⟨f,hf⟩ := T.source_of_pos h o o' hp
    exact R5StarOwnerTransport.source_owner f hf
  · obtain ⟨f,hf⟩ := T.source_of_pos h o' o hp.symm
    exact (R5StarOwnerTransport.source_owner f hf).symm

/-- The stage-independent owner of a present site. -/
def owner (p : Position 3) : Position 2 :=
  if h : T.Present p then (T.reg (T.birth p) (T.birthOcc h)).owner else 0

theorem owner_pos (n : ℕ) (o : T.Occ n) : T.owner (T.pos n o) = (T.reg n o).owner := by
  have hp := T.present_pos n o
  unfold owner; rw [dif_pos hp]
  exact T.owner_of_pos o _ (T.birthOcc_pos hp)

/-! ## Finite owner fibres under the registration envelope -/

/-- The five macroblocks of an owner's envelope. -/
def envelopeBlocks (b : Position 2) : Finset (Position 3) :=
  insert (Paper.GridLayout.slice.embed b)
    (Finset.univ.image fun f : Fin 4 =>
      Paper.GridLayout.slice.embed b + RetentionR5Home.vec (RetentionR5Commit.dirOf f))

theorem envelope_mem {b : Position 2} {out : Prop} {p : Position 3}
    (h : R5StarRootOwnership.EnvelopeAt code.tiles.length b out p) :
    Blocks.blockIndex (ReprR5.blockScale code.tiles.length) p ∈ envelopeBlocks b := by
  rcases h with h | ⟨-,f,hf,-⟩
  · rw [h]; exact Finset.mem_insert_self _ _
  · rw [hf]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩)

/-- Under the envelope every owner has finitely many sites. -/
theorem owner_finite (env : R5StarRootOwnership.RegistrationEnvelope code hcode hseed)
    (b : Position 2) : Set.Finite {p : Position 3 | T.Present p ∧ T.owner p = b} := by
  apply Set.Finite.subset ((envelopeBlocks b).finite_toSet.biUnion
    (fun v _ => (Blocks.cells (ReprR5.blockScale code.tiles.length) v).finite_toSet))
  rintro p ⟨⟨n,o,rfl⟩,hown⟩
  have he := env _ (T.cs n).history (T.cs n).raw (T.cs n).ancestry (T.cs n).materials o
  change R5StarRootOwnership.EnvelopeAt code.tiles.length (T.reg n o).owner
    (R5StarRootOwnership.IsOutgoingSource (T.reg n o)) (T.pos n o) at he
  rw [← T.owner_pos n o, hown] at he
  refine Set.mem_biUnion (envelope_mem he) ?_
  exact (Blocks.mem_cells_iff _ _ _).mpr rfl

end TowerData
end

#print axioms TowerData.iter
#print axioms TowerData.iter_occ_of_pos
#print axioms TowerData.exists_at
#print axioms TowerData.owner_pos
#print axioms TowerData.owner_finite
#print axioms history_nonseed

end Tile.Section4.Round3.R5StarTowerSites
