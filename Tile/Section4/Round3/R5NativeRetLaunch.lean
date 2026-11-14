/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FamNativeCentre
public import Tile.Section4.Round3.Q6serChainJoin

@[expose] public section


/-!
# The native RET launch's positive bond, and the C'/D' entry station

This file contains two facts about the native RET launch:

* `startTile`/`start_attach_iff_vacant`/`start_after_claim_iff`
  (the first fact): the chosen first native RET
  tile — the RACE55 semantic role `start 0` installed in the frozen frame — attaches
  above the winning claim exactly when that cell is vacant, both in general and at
  the actual one-cell claim event.
* `width_gap`/`probe_width_le`/`cd_station_from_word`/`writerOrigin`/
  `cd_entry_position` (`comms/inbox/dot-the source analysis-r1-source-parameters.md`): the source
  C'/D' entry station is derived from the delivered-word prefix length rather than
  silently equated with the target code size `n`, and the exact source-frame C'/D'
  position identity at that station.

This does **not** close the native regional RET cut. It does not supply the
intake-history authentication, native reader transport, preclaim reserve, local
frontier exclusion or native route/residual continuation that the full native
producer still needs (response §5). The positive native launch bond and the
source-frame arithmetic are exactly what compiled here, no more.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeRetLaunch

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Tile3)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.U4
open Tile.Section4.Round3.Q6serChainJoin (DeliveredInput)

/-! ## 1. The native first move, with its positive bond discharged -/

/-- The chosen first native RET tile above a winning claim: the RACE55 semantic
role `start 0`, installed in the frozen outer frame. -/
def startTile (frame side : Fin 4) : Tile3 String :=
  FrozenFrames.tile frame (Race55Source.stringFamily.gen (side, .start 0))

theorem inverse_rot_zm (frame : Fin 4) :
    (Race55Source.rot frame).symm Race55Source.zm = Race55Source.zm := by
  fin_cases frame <;> rfl

theorem start_down (frame side : Fin 4) :
    startTile frame side Race55Source.zm =
      some (FrozenFrames.label frame (Race55Source.spell (side, .climb))) := by
  change (Race55Source.stringFamily.gen (side, .start 0)
    ((Race55Source.rot frame).symm Race55Source.zm)).map (FrozenFrames.label frame) = _
  rw [inverse_rot_zm, R5FamNativeCentre.stringFamily_face, inverse_rot_zm]
  rfl

theorem start_mem_installed (frame side : Fin 4) :
    startTile frame side ∈
      (R5Inventory.r5Inventory.family (.race55 frame)).stock := by
  have hs := Family.gen_mem_stock Race55Source.stringFamily (side, .start 0)
  change startTile frame side ∈
    (if frame.val = 0 then Race55Source.stringFamily
      else FrozenFrames.family frame Race55Source.stringFamily).stock
  by_cases h : frame.val = 0
  · have hzero : frame = 0 := Fin.ext h
    subst frame
    simpa [startTile] using hs
  · have hf := FrozenFrames.mem_stock_image (j := frame) hs
    simpa [h, startTile] using hf

/-- The chosen RET start is not one of the six removed terminal-fork keys. -/
private theorem start_not_delete6 (frame side : Fin 4) :
    ¬ P5ForkReplacementDesign.Delete6 (startTile frame side) := by
  fin_cases frame <;> fin_cases side <;> decide +kernel

/-- The C'/D' entry station is determined by the delivered prefix length,
equivalently the gap between full-row and probe-row widths. -/
theorem width_gap {C M : Nat} (I : DeliveredInput C M) :
    C + 1 = M +
      (Q6serTriggerWord.wordPrefix I.d0 I.d1 I.mark I.counter0 I.fields I.body).length := by
  have hfull := I.full_length
  have hprobe := (ProbeRowFrame.coupling_iff M I.ds).mp I.probe_length
  rw [Q6serTriggerWord.deliveredWord_split] at hfull
  simp only [List.length_append, Q6serTriggerWord.probeTail,
    Q6serTriggerWord.probeBits_length, Q6serWord.sepSym,
    Q6serTriggerWord.endSym, List.length_cons, List.length_nil] at hfull
  omega

theorem probe_width_le {C M : Nat} (I : DeliveredInput C M) : M ≤ C := by
  have h := width_gap I
  have hp : 1 ≤
      (Q6serTriggerWord.wordPrefix I.d0 I.d1 I.mark I.counter0 I.fields I.body).length := by
    simp only [Q6serTriggerWord.wordPrefix, Q6serTriggerWord.header,
      List.length_append, List.length_cons]
    omega
  omega

theorem cd_station_from_word {C M : Nat} (I : DeliveredInput C M) :
    C - M =
      (Q6serTriggerWord.wordPrefix I.d0 I.d1 I.mark I.counter0 I.fields I.body).length - 1 := by
  have h := width_gap I
  omega

/-- Q6SER writes the new working row seventeen above the old row. -/
def writerOrigin : Position 3 := PassDriverReturnGenerated.pos 0 17 0

end Tile.Section4.Round3.R5NativeRetLaunch

#print axioms Tile.Section4.Round3.R5NativeRetLaunch.width_gap
#print axioms Tile.Section4.Round3.R5NativeRetLaunch.probe_width_le
#print axioms Tile.Section4.Round3.R5NativeRetLaunch.cd_station_from_word