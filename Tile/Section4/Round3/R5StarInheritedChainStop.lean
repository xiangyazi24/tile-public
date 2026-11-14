/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived partial result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 7.00 s; standard axioms.

The actual first CHAIN registration inherits the original Q6 stop receipt
from its actual earlier Q6 predecessor's stored Tower material. This is
only the inherited drpStop branch, not a full EntryRecipeCover producer.
-/
import Tile.Section4.Round3.R5StarMaterialStep

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarInheritedChainStop

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Extract existing earlier Tower material, without assuming a cover
producer. Copied locally from the independently drafted extraction helper. -/
theorem earlier_material_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    {target : Stage code}
    (hstage : stage (prevOf T c hc p hp).source = some target)
    (i : Fin (needs hcode hseed target).length) :
    Nonempty (SourceCover (prevOf T c hc) target
      ((needs hcode hseed target).get i)) := by
  have hpN : history.rank p < N := hc ▸ hp
  obtain ⟨m⟩ := (T.2 p hpN).2.2.2 target hstage
  refine ⟨{ recipe := m.recipe i, writer := ?_, auxiliary := ?_ }⟩
  · intro s hs
    let receipt := (m.realized i).writer s hs
    have he : history.rank receipt.occurrence < history.rank p :=
      lt_of_lt_of_le receipt.earlier m.at_or_before
    exact ⟨receipt.occurrence, lt_trans he hp, receipt.source_eq⟩
  · intro s hs
    let receipt := (m.realized i).auxiliary s hs
    have he : history.rank receipt.occurrence < history.rank p :=
      lt_of_lt_of_le receipt.earlier m.at_or_before
    exact ⟨receipt.occurrence, lt_trans he hp, receipt.source_eq⟩

/-- The literal inherited stop is one of the actual Q6 entry needs. -/
theorem q6_stop_need_mem (context : ReceiverContext code) :
    (⟨.cut, context.place Q6serChainMaterial.drpStop⟩ : Need) ∈
      needs hcode hseed (.receiver context .q6) := by
  classical
  unfold needs receiverNeeds
  refine List.mem_map.mpr
    ⟨Q6serChainMaterial.drpStop, Finset.mem_toList.mpr ?_, rfl⟩
  simp [Tdn12Q6serJoin.entryOcc]

/-- The same literal stop is an inhabited CHAIN obligation: the DRP is
the second element of the source blocker list, independent of its widths. -/
theorem chain_stop_need_mem (context : ReceiverContext code) :
    (⟨.cut, context.place Q6serChainMaterial.drpStop⟩ : Need) ∈
      needs hcode hseed (.receiver context .chain) := by
  classical
  unfold needs receiverNeeds
  refine List.mem_map.mpr
    ⟨Q6serChainMaterial.drpStop, Finset.mem_toList.mpr ?_, rfl⟩
  rw [Q6serChainMaterial.drpStop_eq]
  exact PassDriverChain.mem_blockerSet
    (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Reuse the exact source recipe at the inherited site. No writer is
invented: incoming and seed recipes retain all full source/seed fields.
The impossible local Q6 writer branch is eliminated by receiverWriter. -/
def retarget_q6_stop {context : ReceiverContext code} {old need : Need}
    (sameSite : old.position = need.position)
    (stop : need.position = context.place Q6serChainMaterial.drpStop)
    (r : Recipe code hcode hseed (.receiver context .q6) old) :
    {s : Recipe code hcode hseed (.receiver context .chain) need //
      s.writer = r.writer ∧ s.auxiliary = r.auxiliary} := by
  cases r with
  | receiver context phase old writer allowed site =>
    cases writer <;> simp [receiverWriter] at allowed
  | incoming context phase old allowed gate writer target last gateRef sameSource frame site =>
    exact ⟨.incoming context .chain need stop gate writer target last gateRef
      sameSource frame (site.trans sameSite), rfl, rfl⟩
  | seed context phase old allowed anchor word receiver side frame gate tile present =>
    have present' : R5StarDecoderWitness.FullAtomAt
        (simulator code hcode hseed).seed need.position tile := by
      rw [← sameSite]
      exact present
    exact ⟨.seed context .chain need stop anchor word receiver side frame gate tile present',
      rfl, rfl⟩

/-- Source receipts are unchanged when the stop recipe is retargeted. -/
def retarget_q6_stop_cover {c : history.NonseedOccurrence} {prev : Prior history c}
    {context : ReceiverContext code} {old need : Need}
    (sameSite : old.position = need.position)
    (stop : need.position = context.place Q6serChainMaterial.drpStop)
    (cover : SourceCover prev (.receiver context .q6) old) :
    SourceCover prev (.receiver context .chain) need := by
  let r := retarget_q6_stop sameSite stop cover.recipe
  exact {
    recipe := r.val
    writer := fun s hs => cover.writer s (r.property.1.symm.trans hs)
    auxiliary := fun s hs => cover.auxiliary s (by rw [← r.property.2]; exact hs) }

/-- The actual immediate predecessor of CHAIN index zero is a Q6 source
in the identical context. This uses only the actual source edge supplied
by EdgeData. The seed and positive-index CHAIN predecessor cases fail. -/
theorem chain_entry_q6_predecessor {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index))
    (first : index.val = 0) :
    ∃ (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
      (column : Fin context.original.bits.length)
      (old : Fin (context.q6Moves column).length),
      (prevOf T c hc p hp).source = .receiver context (.q6 column old) := by
  rcases hedge with ⟨_, hseedC, hbirthC⟩
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := hseedC a href
    rw [hreg] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨p, hp, _, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      cases edge with
      | q6Chain column old _ _ _ _ => exact ⟨p, hp, column, old, hps⟩
      | chain old current next => omega

/-- Actual inherited-stop producer for a first CHAIN registration. The
only material input is the given Tower, whose existing Q6 local data is
projected here; no SourceCover, MaterialPrior or target producer is assumed. -/
theorem inherited_chain_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index))
    (first : index.val = 0) (need : Need)
    (stop : need.position = context.place Q6serChainMaterial.drpStop) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .chain) need) := by
  classical
  obtain ⟨p, hp, column, old, hsource⟩ :=
    chain_entry_q6_predecessor T c hc reg hedge context index hreg first
  have hstage : stage (prevOf T c hc p hp).source =
      some (.receiver context .q6) := by rw [hsource]; rfl
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (q6_stop_need_mem (hcode := hcode)
    (hseed := hseed) context)
  obtain ⟨cover⟩ := earlier_material_cover T c hc p hp hstage i
  have sameSite : ((needs hcode hseed (.receiver context .q6)).get i).position =
      need.position := by rw [hi]; exact stop.symm
  exact ⟨retarget_q6_stop_cover sameSite stop cover⟩

/-- The actual-index stop branch of the CHAIN entry cover. -/
theorem inherited_chain_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index)) (first : index.val = 0)
    (i : Fin (needs hcode hseed (.receiver context .chain)).length)
    (stop : ((needs hcode hseed (.receiver context .chain)).get i).position =
      context.place Q6serChainMaterial.drpStop) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .chain)
      ((needs hcode hseed (.receiver context .chain)).get i)) :=
  inherited_chain_stop_cover T c hc reg hedge context index hreg first _ stop

/-- In particular the current need list contains an actual index whose
inherited-stop branch is supplied by the preceding Q6 material. -/
theorem inherited_chain_stop_exists {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (hreg : reg.source = .receiver context (.chain index)) (first : index.val = 0) :
    ∃ i : Fin (needs hcode hseed (.receiver context .chain)).length,
      (needs hcode hseed (.receiver context .chain)).get i =
        ⟨.cut, context.place Q6serChainMaterial.drpStop⟩ ∧
      Nonempty (SourceCover (prevOf T c hc) (.receiver context .chain)
        ((needs hcode hseed (.receiver context .chain)).get i)) := by
  classical
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp
    (chain_stop_need_mem (hcode := hcode) (hseed := hseed) context)
  refine ⟨i, hi, inherited_chain_stop_branch T c hc reg hedge context index hreg first i ?_⟩
  rw [hi]

#check inherited_chain_stop_cover
#print axioms inherited_chain_stop_cover
#check inherited_chain_stop_branch
#print axioms inherited_chain_stop_exists

end Tile.Section4.Round3.R5StarInheritedChainStop
