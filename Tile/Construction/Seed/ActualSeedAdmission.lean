/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived partial result verified by designated CHECK.
Actual raw-seed admission, pinned to xiangyazi24/tile@
6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.

This standalone bundle includes the unchanged 215-line cp11 prerequisite
RawSeedHead.lean, SHA256
d461a62508f9b6c2182152bf89af54b3930a8fa4476ef9956167dd2b1ad6ef89.
The only new producer below is raw_seed_admitted: a short application of
the existing source seed_lift. Its conditional assembly is not re-proved.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 8.34 s; standard axioms.
-/
import Tile.Construction.Select.SeamReification
import Tile.Construction.Invariant.ParentPresent

/-
Source-derived partial result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
This standalone candidate copies the narrow U* HEAD fibre transfer and
then classifies an actual raw seed parent at its child's genuine birth.
It derives the active branch, exact gate reference and entire canonical
HEAD node. No stock traversal, new census, model or producer premise is added.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 8.34 s; standard axioms.
-/
import Tile.Construction.Prefix.StationContact
import Tile.Construction.Tower.StarTransfer
import Tile.Construction.Family.N1HeadFibre
import Tile.Construction.Seed.DesiredReceiver
import Tile.Construction.Native.SeedCerts

set_option autoImplicit false

namespace Tile.Construction.Seed.HeadTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The actual typed odd HEAD input label has the existing native seed
launch spelling. Only this literal label and four frame suffixes reduce. -/
theorem head_label_eq (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3))) =
      Tile.Construction.Family.F0TaggedCore.render (Tile.Construction.Prefix.NativeSpell.loHead,
          j) := by
  fin_cases j <;> rfl

/-- Existing typed-label separation excludes this native HEAD label from
every face of N. The U5 witness is the already-installed native reader. -/
theorem head_not_on_new (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Family.F0TaggedCore.render
        (Tile.Construction.Prefix.NativeSpell.loHead, j)) := by
  have witness : Tile.Construction.Prefix.NativeSpell.readerTile j zm =
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Prefix.Spelling.labelSpell (.north (.lo true .head 3)))) := by
    rw [head_label_eq]
    exact Tile.Construction.Prefix.NativeSpell.readerTile_zm j
  simpa only [head_label_eq] using
    (Tile.Construction.Prefix.StationContact.N_no_label (.north (.lo true .head 3)) j
      (Tile.Construction.Prefix.NativeSpell.readerTile j)
          (Tile.Construction.Prefix.NativeSpell.readerTile_installed j)
      zm witness t ht e)

/-- The full repaired U* HEAD fibre lies in the existing U5 fibre. -/
theorem head_star_fibre_subset (j : Fin 4) (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre e
        (some (Tile.Construction.Family.F0TaggedCore.render
            (Tile.Construction.Prefix.NativeSpell.loHead, j))) ⊆
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e
        (some (Tile.Construction.Family.F0TaggedCore.render
            (Tile.Construction.Prefix.NativeSpell.loHead, j))) :=
  Tile.Construction.Tower.StarTransfer.star_fibre_subset_seam e _
    (fun t ht => head_not_on_new j t ht e)

/-- The existing U5 HEAD uniqueness result therefore classifies the
whole attaching tile in U*, rather than merely identifying one port. -/
theorem head_star_no_extra (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : t zm = some (Tile.Construction.Family.F0TaggedCore.render
        (Tile.Construction.Prefix.NativeSpell.loHead, j))) :
    t = Tile.Construction.Prefix.NativeSpell.readerTile j := by
  have h5 := head_star_fibre_subset j zm (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨ht, hf⟩)
  exact Tile.Construction.Family.N1HeadFibre.head_installed_no_extra j t
    (Tile.Construction.Family.Inventory.mem_fibre.mp h5).1 hf

#check head_star_no_extra
#print axioms head_label_eq
#print axioms head_not_on_new
#print axioms head_star_fibre_subset
#print axioms head_star_no_extra

end Tile.Construction.Seed.HeadTransfer

/-! The following producer starts from an actual raw seed parent. It does
not assume a source registration or an already-classified seed contact. -/
namespace Tile.Construction.Seed.RawSeedHead

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos zm zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Seed.HeadTransfer

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An actual nonseed birth cannot occupy a native seed site. -/
theorem birth_seed_vacant (c : history.NonseedOccurrence) :
    (simulator code hcode hseed).seed (history.placement c).position = none := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hv := (Tile.Construction.Invariant.ParentPresent.past_canAttach c past).2.1
  cases hs : (simulator code hcode hseed).seed (history.placement c).position with
  | none => rfl
  | some tile =>
    have hp := Tile.Construction.Tower.BlockedOccupied.seed_present past hs
    rw [hv] at hp
    cases hp

/-- The vertical HEAD displacement is unchanged by any native quarter
turn. Only the four frames and three coordinates of one displacement are
reduced, with no stock traversal or decision table. -/
theorem frame_gate_head (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame) :
    Position.translate zp.step (frame.place (pos (-1) 1 0)) =
      frame.place (pos (-1) 1 1) := by
  have hstep : zp.step = pos 0 0 1 := by
    funext axis
    fin_cases axis <;> decide
  rw [hstep]
  rcases frame with ⟨origin, turn⟩
  funext i
  fin_cases turn <;> fin_cases i <;>
    simp [Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place, Position.translate,
      QuarterTurn.rotatePosition, Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.rho, Tile.Construction.Native.QT.comp, pos,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Existing source spelling identifies the whole canonical HEAD with
the native reader used by the proved U5 fibre theorem. -/
theorem context_head_tile (branch : Fin 4) (head :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    AuthSource.receiverHeadTile
        (Tile.Construction.Seed.DesiredReceiver.context (hcode := hcode) (hseed := hseed) branch
            head) =
      Tile.Construction.Prefix.NativeSpell.readerTile (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) := by
  have hlocal : Tile.Construction.Prefix.Spelling.physicalSpell
      (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu) =
      Tile.Construction.Seed.FirstAttach.firstReaderTile := by
    funext d
    rcases d with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;> rfl
  have hturn : (Tile.Construction.Seed.DesiredReceiver.context (hcode := hcode) (hseed := hseed)
      branch head).turn = Tile.Construction.Seed.MacroSeedLane.sideIdx branch :=
    congrArg Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.turn
      (Tile.Construction.Seed.DesiredReceiver.context_firstFrame branch head)
  unfold AuthSource.receiverHeadTile Tile.Construction.Prefix.NativeSpell.readerTile
  rw [hlocal, hturn]

/-- From the actual raw seed parent: recover its active native branch,
the exact seed gate reference, and the child's entire canonical HEAD node.
This is the physical seed-contact classifier needed before existing
q6FirstMove/seed_lift assembly, not a repetition of that assembly. -/
theorem raw_seed_head (raw : RawSkeleton history) (c : history.NonseedOccurrence)
    (a : Position 3) (href : (raw.parent c).atom.ref = .seed a) :
    ∃ branch : Fin 4,
      (nativeSeedInput code hseed).mask hcode branch = true ∧
      a = seedQ6GatePosition code hseed branch ∧
      ((history.placement c).position, (history.placement c).tile) =
        ((Tile.Construction.Seed.DesiredReceiver.context (hcode := hcode) (hseed := hseed)
            branch (.birth (history.rank c))).headPosition,
         AuthSource.receiverHeadTile
          (Tile.Construction.Seed.DesiredReceiver.context (hcode := hcode) (hseed := hseed)
            branch (.birth (history.rank c)))) := by
  have hbound := (raw.parent c).atom.bound
  rw [href] at hbound
  change a = (raw.parent c).atom.position ∧
    (simulator code hcode hseed).seed a = some (raw.parent c).atom.tile at hbound
  have hp : (simulator code hcode hseed).seed (raw.parent c).atom.position =
      some (raw.parent c).atom.tile := by rw [← hbound.1]; exact hbound.2
  have hv := birth_seed_vacant c
  have hb : 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      ((history.placement c).tile (raw.parent c).direction)
      ((raw.parent c).atom.tile (raw.parent c).direction.opposite) := by
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue] at h
    exact h
  obtain ⟨label, hchild, hparent, _⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mp hb
  have hback : Position.translate (raw.parent c).direction.opposite.step
      (raw.parent c).atom.position = (history.placement c).position := by
    rw [← (raw.parent c).adjacent, Direction.step_opposite, Position.translate_neg]
  rw [Tile.Construction.Platform.Construction.simulator_seed_raw] at hp hv
  have hv' : (Tile.Construction.Seed.MacroSeedValid.fullM
      Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length
      (nativeSeedInput code hseed).origin ((nativeSeedInput code hseed).mask hcode)
      ((nativeSeedInput code hseed).words hcode)).raw
      (Position.translate (raw.parent c).direction.opposite.step
        (raw.parent c).atom.position) = none := by rw [hback]; exact hv
  obtain ⟨hdir, branch, active, hgate, hlabel⟩ :=
    Tile.Construction.Native.SeedCerts.fullM_exposed_at
        Tile.Construction.Seed.Inventory.runtimeLabel
      ((nativeSeedInput code hseed).words_length hcode) hp hparent hv'
  have hgate' : (raw.parent c).atom.position = seedQ6GatePosition code hseed branch := by
    exact hgate.trans (Tile.Construction.Seed.MacroSeedValid.move_eq code.tiles.length
      (nativeSeedInput code hseed).origin branch
      (Tile.Construction.Seed.Columns.gateCell (Tile.Construction.Seed.MacroSeedLane.resOrigin
          code.tiles.length)))
  have hf : (raw.parent c).direction = zm := by
    have h := (Direction.opposite_opposite (raw.parent c).direction).symm
    rw [hdir] at h
    exact h
  have ht : (history.placement c).tile =
      Tile.Construction.Prefix.NativeSpell.readerTile (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) := by
    apply head_star_no_extra _ _ (history.placement_mem c)
    rw [hf, hlabel, Tile.Construction.Prefix.NativeSpell.loHead_render] at hchild
    exact hchild
  have hpos : (history.placement c).position =
      Position.translate zp.step (seedQ6GatePosition code hseed branch) := by
    rw [← hback, hdir, hgate'] <;> rfl
  have hhead : Position.translate zp.step (seedQ6GatePosition code hseed branch) =
      (Tile.Construction.Seed.DesiredReceiver.context (hcode := hcode) (hseed := hseed)
        branch (.birth (history.rank c))).headPosition := by
    rw [← Tile.Construction.Seed.DesiredReceiver.context_gatePosition branch
        (.birth (history.rank c))]
    unfold ReceiverContext.gatePosition ReceiverContext.headPosition
    simpa only [Tile.Construction.Tower.PredSeams.firstFrame_place] using
      frame_gate_head (Tile.Construction.Seed.DesiredReceiver.context (hcode := hcode)
          (hseed := hseed)
        branch (.birth (history.rank c))).firstFrame
  exact ⟨branch, active, hbound.1.trans hgate',
    Prod.ext (hpos.trans hhead) (ht.trans (context_head_tile branch
        (.birth (history.rank c))).symm)⟩

#check raw_seed_head
#print axioms raw_seed_head

end Tile.Construction.Seed.RawSeedHead

/-! ## Actual raw-seed SourceRegistration branch -/
namespace Tile.Construction.Seed.ActualSeedAdmission

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The actual seed-parent branch of SourceRegistration. The active
native branch, full seed anchor, first Q6 role and whole child node are
constructed from the raw contact; no source-registration premise occurs.
The conclusion holds for any prior, without an extra prior-correctness
premise, because the existing seed_lift needs no earlier birth binding. -/
theorem raw_seed_admitted (raw : RawSkeleton history)
    (c : history.NonseedOccurrence) (prev : Prior history c)
    (a : Position 3) (href : (raw.parent c).atom.ref = .seed a) :
    Tile.Construction.Select.SeamLifts.Admitted raw c prev := by
  obtain ⟨branch, active, hgate, hnode⟩ :=
    Tile.Construction.Seed.RawSeedHead.raw_seed_head raw c a href
  let r := Tile.Construction.Seed.DesiredReceiver.context (hcode := hcode) (hseed := hseed)
    branch (.birth (history.rank c))
  obtain ⟨column, index, firstColumn, first, firstMove⟩ :=
    Tile.Construction.Select.SeamReification.q6FirstMove hcode hseed r
  refine Tile.Construction.Select.SeamLifts.seed_lift raw c prev
    (Tile.Construction.Native.SeedGate.seed_anchor_of_active code hcode hseed branch active)
    r column index rfl rfl rfl ?_ rfl ?_ rfl
    firstColumn first firstMove ?_ ?_
  · exact Tile.Construction.Seed.DesiredReceiver.context_firstFrame branch (.birth (history.rank c))
  · exact href.trans (congrArg Tile.Construction.Passes.Out.OutgoingSource.EntryRef.seed hgate)
  · exact congrArg Prod.fst hnode
  · exact congrArg Prod.snd hnode

#check raw_seed_admitted
#print axioms raw_seed_admitted

end Tile.Construction.Seed.ActualSeedAdmission
