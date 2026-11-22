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
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.BlockedOccupied

set_option autoImplicit false

namespace Tile.Construction.Prefix.InitialGateCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An already classified Initial registration retains the whole seed
anchor and its native seed lookup. SeedGate aligns that lookup with this
exact need; there is no extra seed-presence premise. -/
theorem seed_initial_gate_cover {c : history.NonseedOccurrence}
    (prev : Prior history c) (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hinit : (AuthSource.receiver context (.q6 column index) :
      AuthSource code hcode hseed).Initial parent self)
    (need : Need) (site : need.position = context.place
        Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate) :
    Nonempty (SourceCover prev (.receiver context .q6) need) := by
  obtain ⟨anchor, word, receiver, side, frame, gate, _, _, _, _⟩ := hinit
  have hposition : need.position = seedQ6GatePosition code hseed anchor.branch := by
    rw [site]
    change context.place (Tile.Checker.TreeStock.pos (-1) 1 0) = _
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, frame,
        Tile.Construction.Tower.BlockedOccupied.seed_gate]
  have present : Tile.Construction.Prefix.DecoderWitness.FullAtomAt
      (simulator code hcode hseed).seed
      need.position anchor.gateTile := by
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt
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
    (need : Need) (site : need.position = context.place
        Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate) :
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
        exact Tile.Construction.Tower.PredSeams.tdnGateSeam before context target last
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
      context.place Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  initial_gate_cover T c hc reg hedge context column index hreg firstColumn first _ site

#check initial_gate_branch
#print axioms initial_gate_cover

end Tile.Construction.Prefix.InitialGateCover
