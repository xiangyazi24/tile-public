/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectInput
import Tile.Section4.Round3.R5StarOrientationSelectChecked
import Tile.Section4.Round3.R5StarOrientationSeed

/-!
# Actual-seed occupancy for every even SELECT station occurrence

Every initialized physical alias has an occupied designated predecessor.
The initial input is downward. Every other input is a checked source face,
whose installed BF namespace differs from the actual seed port namespace.
No assertion that a SELECT tile cannot occur in the seed is needed.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectSeed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect R5SelExhaustion R5SelectCertNative
open R5StarOrientationSelectOccurrence R5StarOrientationSelectInput

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows
  DelayDepositRepairStock.starInventory R5StarConstruction.simulator

/-- The literal BF namespace fixes byte seven, independently of all suffixes. -/
theorem digitBF_char7 {k : Fin 4} {label : String} (h : DigitBF k label) :
    label.toList[7]? = some 'B' := by
  obtain ⟨rest, rfl⟩ := h
  rw [String.append_assoc, String.toList_append] <;> rfl

/-- The actual native seed port has byte seven 'n', so no BF label is a port. -/
theorem digitBF_not_port {k : Fin 4} {label : String} (h : DigitBF k label) :
    ¬ R5SeedRootedNative.portP label := by
  rintro ⟨j, rfl⟩
  have hc := (digitBF_char7 h).symm.trans (R5SeedRootedNative.port_char j)
  have hn := congrArg Char.toNat (Option.some.inj hc)
  change (66 : Nat) = 110 at hn
  omega

/-- Positive-index native inputs are in the exact certificate domain, even
though an outward-contact wrapper intentionally excludes input faces. -/
theorem noninitial_input_checked {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index ≠ 0) : Checked (tab k) o.sourceTile o.sourcePred := by
  obtain ⟨a, ha⟩ := rowOf_exists (tab k).base.data (tab k).base.wf
    o.row o.row_mem
  have hbp : ((tab k).base.data.pick o.row.s o.row.b a).1 = o.row.bp :=
    congrArg Row.bp ha
  have hx : ((tab k).base.data.slots o.row.b
      ((tab k).base.data.pick o.state o.row.b a).1)[o.index]? = some o.slot := by
    change ((tab k).base.data.slots o.row.b
      ((tab k).base.data.pick o.row.s o.row.b a).1)[o.index]? = some o.slot
    rw [hbp]
    exact o.slot_at
  have ht : (tab k).base.data.tile o.slot.2.1
      ((tab k).base.data.rowOf o.state o.row.b a) = o.sourceTile := by
    change (tab k).base.data.tile o.slot.2.1
      ((tab k).base.data.rowOf o.row.s o.row.b a) = o.sourceTile
    rw [ha] <;> rfl
  have hc := R5StarOrientationSelectChecked.slot_checked k o.state o.row.b a
    o.index o.slot hx o.sourcePred
    (by simpa only [ht] using source_input_nonblank o) (fun h => hj h.1)
  simpa only [ht] using hc

/-- Every noninitial native input's actual installed label is in the BF
namespace. H0 is applied only after proving the actual input Checked. -/
theorem noninitial_input_digitBF {k : Fin 4} (o : EvenOccurrence k)
    (hj : o.index ≠ 0) (l : Label) (hl : o.sourceTile o.sourcePred = some l) :
    DigitBF k (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
      (FamilySelectSpelling.spell k (false, l))) := by
  have hbf := R5CertSelNativeProved.H0 k l
    ⟨o.sourceTile, o.sourcePred, noninitial_input_checked o hj, hl⟩
  change DigitBF k (FamilySelectSpelling.spell k (false, l) ++
    FrozenFrames.suffix (CBPElbow.cbpFrameIndex k))
  exact hbf.append _

/-- Every actual initialized physical alias, including the singleton centre,
has an occupied neighbour in this occurrence's designated input direction. -/
theorem seed_occupied (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    {k : Fin 4} (o : EvenOccurrence k)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
      some o.tile) :
    ∃ neighbour, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position o.pred) = some neighbour := by
  obtain ⟨l, hl⟩ := source_input_exists o
  apply R5StarOrientationSeed.occupied_of_input code hcode hseed position
    o.tile o.pred _ hvalue (o.input_of_source l hl)
  intro hexposed
  by_cases hj : o.index = 0
  · have hp : o.pred = zm := by
      change σk k o.sourcePred = zm
      rw [o.sourcePred_zero hj]
      exact R5StarOrientationSelectHeader.frame_zm k
    have hbad : (zm : Direction 3) = zp := hp.symm.trans hexposed.1
    cases hbad
  · exact digitBF_not_port (noninitial_input_digitBF o hj l hl) hexposed.2

end Tile.Section4.Round3.R5StarOrientationSelectSeed

#print axioms Tile.Section4.Round3.R5StarOrientationSelectSeed.seed_occupied
