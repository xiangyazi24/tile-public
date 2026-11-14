/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived partial result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 6.34 s; standard axioms.

The literal initialGate branch of Q6 EntryRecipeCover, extracted from the
actual current EdgeData. Existing seed_gate and tdnGateSeam supply both
coordinate seams. No registration/classifier, material, or seam producer
is assumed. This is only the gate branch, not the full Q6 entry cover.
-/
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarBlockedOccupied

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarInitialGateCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The literal gate is an actual Q6 entry need. -/
theorem q6_gate_need_mem (context : ReceiverContext code) :
    (⟨.cut, context.place Tdn12Q6serJoin.initialGate⟩ : Need) ∈
      needs hcode hseed (.receiver context .q6) := by
  classical
  unfold needs receiverNeeds
  refine List.mem_map.mpr
    ⟨Tdn12Q6serJoin.initialGate, Finset.mem_toList.mpr ?_, rfl⟩
  simp [Tdn12Q6serJoin.entryOcc]

/-- An already classified Initial registration retains the whole seed
anchor and its native seed lookup. SeedGate aligns that lookup with this
exact need; there is no extra seed-presence premise. -/
theorem seed_initial_gate_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (parent self : R5StarOutgoingSource.EntryRef)
    (hinit : (AuthSource.receiver context (.q6 column index) :
      AuthSource code hcode hseed).Initial parent self)
    (need : Need) (site : need.position = context.place Tdn12Q6serJoin.initialGate) :
    Nonempty (SourceCover prev (.receiver context .q6) need) := by
  obtain ⟨anchor, word, receiver, side, frame, gate, _, _, _, _⟩ := hinit
  have hposition : need.position = seedQ6GatePosition code hseed anchor.branch := by
    rw [site]
    change context.place (Tile.Checker.TreeStock.pos (-1) 1 0) = _
    rw [← R5StarPredSeams.firstFrame_place, frame, R5StarBlockedOccupied.seed_gate]
  have present : R5StarDecoderWitness.FullAtomAt (simulator code hcode hseed).seed
      need.position anchor.gateTile := by
    unfold R5StarDecoderWitness.FullAtomAt
    rw [hposition]
    exact anchor.gate_present
  refine ⟨{
    recipe := .seed context .q6 need True.intro anchor word receiver side frame gate
      anchor.gateTile present
    writer := ?_
    auxiliary := ?_ }⟩
  · intro s hs
    cases hs
  · intro s hs
    simp [Recipe.auxiliary] at hs

/-- At the actual Q6 entry the raw parent is either the retained native
seed anchor or the final incoming gate. In the incoming case that same
earlier gate supplies both the writer and auxiliary source receipts. -/
theorem initial_gate_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (hreg : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (need : Need) (site : need.position = context.place Tdn12Q6serJoin.initialGate) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  rcases hedge with ⟨_, hseedC, hbirthC⟩
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := hseedC a href
    rw [hreg] at hi
    exact seed_initial_gate_cover (prevOf T c hc) context column index _ _ hi need site
  | birth m =>
    obtain ⟨p, hp, _, he⟩ := hbirthC m href
    rw [hreg] at he
    generalize hps : (prevOf T c hc p hp).source = ps at he
    cases he with
    | receiver _ before _ edge =>
      cases edge with
      | q6 col old current next => omega
      | q6Column oldColumn currentColumn old current next last zero => omega
    | outgoingReceiver before _ _ _ target last gateRef zeroColumn zero =>
      have gateSite : before.position = need.position := by
        rw [site]
        exact R5StarPredSeams.tdnGateSeam before context target last
      refine ⟨{
        recipe := .incoming context .q6 need True.intro before before target last gateRef
          rfl rfl gateSite
        writer := ?_
        auxiliary := ?_ }⟩
      · intro s hs
        cases hs
        exact ⟨p, hp, hps⟩
      · intro s hs
        simp only [Recipe.auxiliary, List.mem_singleton] at hs
        subst s
        exact ⟨p, hp, hps⟩

/-- The actual-index gate branch of the Q6 entry cover. -/
theorem initial_gate_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (hreg : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      context.place Tdn12Q6serJoin.initialGate) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  initial_gate_cover T c hc reg hedge context column index hreg firstColumn first _ site

/-- An inhabited current obligation, with its actual source cover. -/
theorem initial_gate_exists {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (hreg : reg.source = .receiver context (.q6 column index))
    (firstColumn : column.val = 0) (first : index.val = 0) :
    ∃ i : Fin (needs hcode hseed (.receiver context .q6)).length,
      (needs hcode hseed (.receiver context .q6)).get i =
        ⟨.cut, context.place Tdn12Q6serJoin.initialGate⟩ ∧
      Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
        ((needs hcode hseed (.receiver context .q6)).get i)) := by
  classical
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp
    (q6_gate_need_mem (hcode := hcode) (hseed := hseed) context)
  refine ⟨i, hi, initial_gate_branch T c hc reg hedge context column index hreg
    firstColumn first i ?_⟩
  rw [hi]

#check initial_gate_branch
#print axioms initial_gate_cover
#print axioms initial_gate_exists

end Tile.Section4.Round3.R5StarInitialGateCover
