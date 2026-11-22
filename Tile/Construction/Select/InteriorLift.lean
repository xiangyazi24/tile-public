/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.SeamLifts
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Invariant.ParentPresent

/-!
# Interior source lifts of `SourceRegistration`: the birth contact and the receiver family

Review the source analysis §§2.1, 4, 5.1.  At an occurrence `c` on top of a corrected tower whose
raw parent is a birth `p` with registered source `s`, the actual child is physically

* at `q = nbr s.move.1 e` with `e = (raw.parent c).direction.opposite`,
* a U* stock tile `t` with `0 < bondStrength
  Tile.Construction.Platform.TileNumbering.glue.interactionLaw s.move.2 t e`,
* at a cell outside `s.Blk` (Lemma M, `Tile.Construction.Tower.BlockedOccupied.blk_occupied`, and
  the vacancy of the child's own cell in its finite past)

(`birth_contact`).  Hence any physical contact classification of `s` of the form
"blocked, or a source successor at that neighbour with that tile" registers `c`.

For the receiver family this module proves the whole source-lift half (`receiver_lift`: every
`ReceiverEdge` successor whose move is the actual node is admitted, with the inherited HEAD
witness), and the receiver interior registration from the per-role physical contact
`ReceiverContact` (`receiver_interior`).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Select.SeamLifts
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-! ## 1. The physical birth at a birth parent -/

section Birth
variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

/-! ## 2. The receiver family: the source-lift half -/

section Receiver
variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

/-- The inherited HEAD witness of a receiver successor (a successor never re-enters the
initial Q6 role). -/
theorem receiver_rootBound (context : ReceiverContext code)
    (before after : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (edge : ReceiverEdge before after) :
    (AuthSource.receiver context after : AuthSource code hcode hseed).RootBound history c := by
  have hroot := (prevOf T c hc p hp).root_bound
  rw [hs] at hroot
  obtain ⟨⟨head, href, hle, hhp, hht⟩, -⟩ := hroot
  refine ⟨⟨head, href, le_trans hle (le_of_lt hp), hhp, hht⟩, ?_⟩
  cases edge with
  | q6 c' i j next =>
    intro _ hj
    exact absurd (hj ▸ next) (by omega)
  | q6Column c' d i j column last first =>
    intro hd _
    exact absurd (hd ▸ column) (by omega)
  | _ => trivial

include hpar in
/-- **Receiver source-lift half.** Every receiver successor of the parent's registered role
whose move is the actual node admits `c`. -/
theorem receiver_lift (context : ReceiverContext code)
    (before after : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (edge : ReceiverEdge before after)
    (node : after.move = ((history.placement c).position, (history.placement c).tile)) :
    Admitted raw c (prevOf T c hc) := by
  apply admit_birth raw c p hp (prevOf T c hc) hpar (.receiver context after) node trivial
    (receiver_rootBound T c hc p hp context before after hs edge) trivial
  · rw [hs]
    exact AuthSourceEdge.receiver context before after edge
  · intro d h
    cases h

/-! ## 3. The receiver physical contact and the interior registration -/

/-- **Receiver contact** at one source role: every positive U* contact of the role's tile is
at a blocked cell of the role, or is a receiver successor of the role at that neighbour with
that full tile.  This is the physical classification of the role's outgoing faces in its own
context (the source analysis §4 `ForwardFibreAt`, restricted to the receiver graph). -/
def ReceiverContact (context : ReceiverContext code) (before : ReceiverRole hcode hseed context) :
    Prop :=
  ∀ (e : Direction 3) (t : TileType 3 (GluePort String)),
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.move.2 t
        e →
    nbr before.move.1 e ∈ (AuthSource.receiver context before : AuthSource code hcode hseed).Blk ∨
      ∃ after : ReceiverRole hcode hseed context,
        ReceiverEdge before after ∧ after.move = (nbr before.move.1 e, t)

include hpar in
/-- **Receiver interior registration.** A birth whose parent is registered as a receiver role
with the receiver contact is admitted. -/
theorem receiver_interior (context : ReceiverContext code)
    (before : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (contact : ReceiverContact context before) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨hq, hstock, hbond, hfree⟩ := birth_contact T c hc p hp hpar
  rw [hs] at hq hbond hfree
  change (history.placement c).position = nbr before.move.1 _ at hq
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.move.2
      _ _ at hbond
  rcases contact _ _ hstock hbond with hblk | ⟨after, edge, hmove⟩
  · rw [← hq] at hblk
    exact absurd hblk hfree
  · rw [← hq] at hmove
    exact receiver_lift T c hc p hp hpar context before after hs edge hmove

end Receiver

end

#print axioms bond_flip
#print axioms birth_contact
#print axioms receiver_rootBound
#print axioms receiver_lift
#print axioms receiver_interior

end Tile.Construction.Select.InteriorLift
