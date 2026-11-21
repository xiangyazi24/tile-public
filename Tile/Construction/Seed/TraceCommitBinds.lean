/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.TraceCommitSound
import Tile.Simulation.CanonicalTargetAttach

/-!
# The whole commit obligation, as one statement about a completed row

`TraceCommitCases` splits the commit into a centre-last and a row-last branch,
and `TraceRowBinds` discharges the row-last one.  The split is worth keeping
for a construction that treats the branches differently, but it is not needed:
both branches conclude the same thing and have the same physical content.  What
the target step needs is only that the block's *after* reading names a
candidate binding a neighbour that already decoded, and the before-state
hypothesis it needs -- that the block did not decode -- is the same in both.

So the commit obligation of the compiled paper program is one statement,
`CompleteRowBinds`, and this module proves the paper event theorem from it.
Which of the two branches produced the reading never enters the argument.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.TraceCommitBinds

open Tile.ATAM
open Tile.Simulation
open Tile.Construction.Encoding.BindingMatrix
open Tile.Construction.Seed.TraceDecoder
open Tile.Construction.Seed.TraceCommitSound

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {Side : Type}
  {program : ProgramData}
  (R : TraceReaders index program.scale code Side)
  (hvalid : program.DecoderValid index code)
  (slice : Blocks.SliceEmbedding 2 d)
  (simulator : System d Label)

/-- **The commit obligation of the compiled paper program, in one statement.**
Whenever a placement makes a block's centre-owner and completed-row reading
appear where the block had no reading at all, the candidate that row selects
positively binds a tile id the neighbour across its slot already decodes to. -/
def CompleteRowBinds : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.OneStepEvent before after →
    simulator.Producible before →
    ∀ (x : Geometry.Position 2) (owner : Side) (j : Fin code.tiles.length),
      traceDecode R (blockAt slice simulator before x) = none →
      R.centerOwner (blockAt slice simulator after x) = some owner →
      R.selectionComplete (blockAt slice simulator after x) owner = some j →
      ∃ (o : ℕ) (slot : DirectionSlot),
        ∃ _ho : o < code.tiles.length,
          PositivelyBinds code o slot j.val ∧
            (program.representation index code hvalid).represented slice before.1
                (nbr x slot.direction.opposite) = some (code.tileOfId o)

/-- **The commit obligation, discharged.** -/
theorem traceCommitAttachable_of_completeRowBinds
    (hrows : program.decoder = traceRows index program.scale R)
    (hcode : code.Valid) (htemp : code.temperature = 1)
    (h : CompleteRowBinds R hvalid slice simulator) :
    TraceCommitAttachable R hvalid slice simulator (code.system hcode) := by
  intro before after event hbefore x owner j hnone howner hsel alpha halpha hdecode
  obtain ⟨o, slot, ho, hbind, hnbr⟩ := h event hbefore x owner j hnone howner hsel
  have hvac : alpha.1 x = none := by
    rw [hdecode, Tile.Construction.Seed.TraceCommitSound.represented_eq_trace R hrows hvalid slice
      before.1 x, hnone]
    rfl
  have hnbr' : alpha.1 (nbr x slot.direction.opposite)
      = some (code.tileOfId o) := by rw [hdecode]; exact hnbr
  have hattach := CanonicalTargetAttach.canAttach_of_positivelyBinds code hcode
    htemp alpha x hvac ho j.isLt slot hnbr' hbind
  rw [CanonicalTargetAttach.tileOfId_eq code j.isLt] at hattach
  exact hattach

/-- **Paper one-step commit soundness of the compiled trace program, from one
physical statement.** -/
theorem paperOneStepCommitSound_of_completeRowBinds
    (hrows : program.decoder = traceRows index program.scale R)
    (hcode : code.Valid) (htemp : code.temperature = 1)
    (h : CompleteRowBinds R hvalid slice simulator) :
    Tile.Simulation.Simulation.PaperOneStepCommitSound
      (program.representation index code hvalid) slice simulator
      (code.system hcode) :=
  paperOneStepCommitSound_of_traceCommitAttachable R hrows hvalid slice simulator
    (code.system hcode)
    (traceCommitAttachable_of_completeRowBinds R hvalid slice simulator hrows
      hcode htemp h)

end Tile.Construction.Seed.TraceCommitBinds

namespace Tile.Construction.Seed.TraceCommitBinds
#print axioms CompleteRowBinds
#print axioms traceCommitAttachable_of_completeRowBinds
#print axioms paperOneStepCommitSound_of_completeRowBinds
end Tile.Construction.Seed.TraceCommitBinds
