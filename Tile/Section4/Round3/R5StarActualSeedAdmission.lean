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
import Tile.Section4.Round3.R5StarSeamReification
import Tile.Section4.Round3.R5StarParentPresent

/-
Source-derived partial result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
This standalone candidate copies the narrow U* HEAD fibre transfer and
then classifies an actual raw seed parent at its child's genuine birth.
It derives the active branch, exact gate reference and entire canonical
HEAD node. No stock traversal, new census, model or producer premise is added.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 8.34 s; standard axioms.
-/
import Tile.Section4.Round3.R5StarQ6StationContact
import Tile.Section4.Round3.R5StarStarTransfer
import Tile.Section4.Round3.N1HeadFibre
import Tile.Section4.Round3.R5StarSeedDesiredReceiver
import Tile.Section4.Round3.R5NativeSeedCerts

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSeedHeadTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (zm)
open Tile.Section4.U4

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N

/-- The actual typed odd HEAD input label has the existing native seed
launch spelling. Only this literal label and four frame suffixes reduce. -/
theorem head_label_eq (j : Fin 4) :
    FrozenFrames.label j
      (Q6StructuralSpelling.labelSpell (.north (.lo true .head 3))) =
      FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j) := by
  fin_cases j <;> rfl

/-- Existing typed-label separation excludes this native HEAD label from
every face of N. The U5 witness is the already-installed native reader. -/
theorem head_not_on_new (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.N) (e : Direction 3) :
    t e ≠ some (FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j)) := by
  have witness : R5Q6NativeSpell.readerTile j zm =
      some (FrozenFrames.label j
        (Q6StructuralSpelling.labelSpell (.north (.lo true .head 3)))) := by
    rw [head_label_eq]
    exact R5Q6NativeSpell.readerTile_zm j
  simpa only [head_label_eq] using
    (R5StarQ6StationContact.N_no_label (.north (.lo true .head 3)) j
      (R5Q6NativeSpell.readerTile j) (R5Q6NativeSpell.readerTile_installed j)
      zm witness t ht e)

/-- The full repaired U* HEAD fibre lies in the existing U5 fibre. -/
theorem head_star_fibre_subset (j : Fin 4) (e : Direction 3) :
    DelayDepositRepairStock.starInventory.fibre e
        (some (FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j))) ⊆
      P5SeamRepair.r5InventorySeam.fibre e
        (some (FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j))) :=
  R5StarStarTransfer.star_fibre_subset_seam e _
    (fun t ht => head_not_on_new j t ht e)

/-- The existing U5 HEAD uniqueness result therefore classifies the
whole attaching tile in U*, rather than merely identifying one port. -/
theorem head_star_no_extra (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : t zm = some (FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j))) :
    t = R5Q6NativeSpell.readerTile j := by
  have h5 := head_star_fibre_subset j zm (Inventory.mem_fibre.mpr ⟨ht, hf⟩)
  exact N1HeadFibre.head_installed_no_extra j t
    (Inventory.mem_fibre.mp h5).1 hf

#check head_star_no_extra
#print axioms head_label_eq
#print axioms head_not_on_new
#print axioms head_star_fibre_subset
#print axioms head_star_no_extra

end Tile.Section4.Round3.R5StarSeedHeadTransfer

/-! The following producer starts from an actual raw seed parent. It does
not assume a source registration or an already-classified seed contact. -/
namespace Tile.Section4.Round3.R5StarRawSeedHead

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos zm zp)
open R5StarHistory R5StarSource
open R5StarSeedHeadTransfer

attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An actual nonseed birth cannot occupy a native seed site. -/
theorem birth_seed_vacant (c : history.NonseedOccurrence) :
    (simulator code hcode hseed).seed (history.placement c).position = none := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hv := (R5StarParentPresent.past_canAttach c past).2.1
  cases hs : (simulator code hcode hseed).seed (history.placement c).position with
  | none => rfl
  | some tile =>
    have hp := R5StarBlockedOccupied.seed_present past hs
    rw [hv] at hp
    cases hp

/-- The vertical HEAD displacement is unchanged by any native quarter
turn. Only the four frames and three coordinates of one displacement are
reduced, with no stock traversal or decision table. -/
theorem frame_gate_head (frame : R5StarOutgoingSource.NativeFrame) :
    Position.translate zp.step (frame.place (pos (-1) 1 0)) =
      frame.place (pos (-1) 1 1) := by
  have hstep : zp.step = pos 0 0 1 := by
    funext axis
    fin_cases axis <;> decide
  rw [hstep]
  rcases frame with ⟨origin, turn⟩
  funext i
  fin_cases turn <;> fin_cases i <;>
    simp [R5StarOutgoingSource.NativeFrame.place, Position.translate,
      QuarterTurn.rotatePosition, QT.rhoPow, QT.rho, QT.comp, pos,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Existing source spelling identifies the whole canonical HEAD with
the native reader used by the proved U5 fibre theorem. -/
theorem context_head_tile (branch : Fin 4) (head : R5StarOutgoingSource.EntryRef) :
    AuthSource.receiverHeadTile
        (R5StarSeedDesiredReceiver.context (hcode := hcode) (hseed := hseed) branch head) =
      R5Q6NativeSpell.readerTile (MacroSeedR5Lane.sideIdx branch) := by
  have hlocal : Q6StructuralSpelling.physicalSpell
      (Q6StructuralReader.readerTile true .head true .lu) =
      R5SeedFirstAttach.firstReaderTile := by
    funext d
    rcases d with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;> rfl
  have hturn : (R5StarSeedDesiredReceiver.context (hcode := hcode) (hseed := hseed)
      branch head).turn = MacroSeedR5Lane.sideIdx branch :=
    congrArg R5StarOutgoingSource.NativeFrame.turn
      (R5StarSeedDesiredReceiver.context_firstFrame branch head)
  unfold AuthSource.receiverHeadTile R5Q6NativeSpell.readerTile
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
        ((R5StarSeedDesiredReceiver.context (hcode := hcode) (hseed := hseed)
            branch (.birth (history.rank c))).headPosition,
         AuthSource.receiverHeadTile
          (R5StarSeedDesiredReceiver.context (hcode := hcode) (hseed := hseed)
            branch (.birth (history.rank c)))) := by
  have hbound := (raw.parent c).atom.bound
  rw [href] at hbound
  change a = (raw.parent c).atom.position ∧
    (simulator code hcode hseed).seed a = some (raw.parent c).atom.tile at hbound
  have hp : (simulator code hcode hseed).seed (raw.parent c).atom.position =
      some (raw.parent c).atom.tile := by rw [← hbound.1]; exact hbound.2
  have hv := birth_seed_vacant c
  have hb : 0 < R5Platform.glue.bond
      ((history.placement c).tile (raw.parent c).direction)
      ((raw.parent c).atom.tile (raw.parent c).direction.opposite) := by
    have h := (raw.parent c).positive
    rw [R5StarConstruction.simulator_glue] at h
    exact h
  obtain ⟨label, hchild, hparent, _⟩ :=
    (GluePhysics.bond_pos_iff R5Platform.glue _ _).mp hb
  have hback : Position.translate (raw.parent c).direction.opposite.step
      (raw.parent c).atom.position = (history.placement c).position := by
    rw [← (raw.parent c).adjacent, Direction.step_opposite, Position.translate_neg]
  rw [R5StarConstruction.simulator_seed_raw] at hp hv
  have hv' : (MacroSeedR5Valid.fullM R5SeedInventory.runtimeLabel code.tiles.length
      (nativeSeedInput code hseed).origin ((nativeSeedInput code hseed).mask hcode)
      ((nativeSeedInput code hseed).words hcode)).raw
      (Position.translate (raw.parent c).direction.opposite.step
        (raw.parent c).atom.position) = none := by rw [hback]; exact hv
  obtain ⟨hdir, branch, active, hgate, hlabel⟩ :=
    R5NativeSeedCerts.fullM_exposed_at R5SeedInventory.runtimeLabel
      ((nativeSeedInput code hseed).words_length hcode) hp hparent hv'
  have hgate' : (raw.parent c).atom.position = seedQ6GatePosition code hseed branch := by
    exact hgate.trans (MacroSeedR5Valid.move_eq code.tiles.length
      (nativeSeedInput code hseed).origin branch
      (SeedColumns.gateCell (MacroSeedR5Lane.resOrigin code.tiles.length)))
  have hf : (raw.parent c).direction = zm := by
    have h := (Direction.opposite_opposite (raw.parent c).direction).symm
    rw [hdir] at h
    exact h
  have ht : (history.placement c).tile =
      R5Q6NativeSpell.readerTile (MacroSeedR5Lane.sideIdx branch) := by
    apply head_star_no_extra _ _ (history.placement_mem c)
    rw [hf, hlabel, R5Q6NativeSpell.loHead_render] at hchild
    exact hchild
  have hpos : (history.placement c).position =
      Position.translate zp.step (seedQ6GatePosition code hseed branch) := by
    rw [← hback, hdir, hgate'] <;> rfl
  have hhead : Position.translate zp.step (seedQ6GatePosition code hseed branch) =
      (R5StarSeedDesiredReceiver.context (hcode := hcode) (hseed := hseed)
        branch (.birth (history.rank c))).headPosition := by
    rw [← R5StarSeedDesiredReceiver.context_gatePosition branch (.birth (history.rank c))]
    unfold ReceiverContext.gatePosition ReceiverContext.headPosition
    simpa only [R5StarPredSeams.firstFrame_place] using
      frame_gate_head (R5StarSeedDesiredReceiver.context (hcode := hcode) (hseed := hseed)
        branch (.birth (history.rank c))).firstFrame
  exact ⟨branch, active, hbound.1.trans hgate',
    Prod.ext (hpos.trans hhead) (ht.trans (context_head_tile branch (.birth (history.rank c))).symm)⟩

#check raw_seed_head
#print axioms raw_seed_head

end Tile.Section4.Round3.R5StarRawSeedHead

/-! ## Actual raw-seed SourceRegistration branch -/
namespace Tile.Section4.Round3.R5StarActualSeedAdmission

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain

attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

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
    R5StarSeamLifts.Admitted raw c prev := by
  obtain ⟨branch, active, hgate, hnode⟩ :=
    R5StarRawSeedHead.raw_seed_head raw c a href
  let r := R5StarSeedDesiredReceiver.context (hcode := hcode) (hseed := hseed)
    branch (.birth (history.rank c))
  obtain ⟨column, index, firstColumn, first, firstMove⟩ :=
    R5StarSeamReification.q6FirstMove hcode hseed r
  refine R5StarSeamLifts.seed_lift raw c prev
    (R5StarNativeSeedGate.seed_anchor_of_active code hcode hseed branch active)
    r column index rfl rfl rfl ?_ rfl ?_ rfl
    firstColumn first firstMove ?_ ?_
  · exact R5StarSeedDesiredReceiver.context_firstFrame branch (.birth (history.rank c))
  · exact href.trans (congrArg R5StarOutgoingSource.EntryRef.seed hgate)
  · exact congrArg Prod.fst hnode
  · exact congrArg Prod.snd hnode

#check raw_seed_admitted
#print axioms raw_seed_admitted

end Tile.Section4.Round3.R5StarActualSeedAdmission
