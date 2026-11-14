/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationCone
import Tile.Section4.Round3.R5StarQ6StationContact
import Tile.Section4.Round3.R5StarQ6WorkingResetContact
import Tile.Section4.Round3.R5StarQ6PeriodicReturnContact
import Tile.Section4.Round3.R5StarQ6SealReceivers

/-!
# Orientation cone, odd Q6 core: the source roles and their cone cases

The first block of the cone `Src` of `R5StarOrientationCone` (field `orientation`): the odd Q6SER
stations, the odd working reset, the odd periodic return and the retained odd seal, in every
installed frame `turn`.  Each role is given its certificate tile (`tile`, a `PaperStatic.Tile`:
U* membership and nonblankness from the family modules) and its designated input (`input`, the
family's own input face).

`Case s` is the `ConeLaw` clause of one source: a positive U* bond of `tile s` is on `input s`,
or the partner is the tile of a source `s'` whose input is the opposite face.  The family laws
`R5StarQ6StationContact.positive_contact`, `R5StarQ6WorkingResetContact.positive_contact` and
`R5StarQ6PeriodicReturnContact.positive_contact` are translated into this form (`station_case`,
`reset_case`, `return_case`); their named children (the working-reset head on `ym`, the
periodic-return entrance on `zp`, the seal cap on `xp`) are sources of this block with exactly those
inputs.  `hin`: every input face is nonblank.

Not here: the seal case (its PROBE-launch output needs the PROBE receiver identification,
`R5StarQ6SealReceivers.positive_contact_internal` third branch) and the port-face exclusion `hinOK`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationOddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open OwnedFrame (turnJ turnJ_opp tile_face)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- The odd Q6 core sources: framed station occurrences, working-reset roles, periodic-return
roles and retained seal roles. -/
inductive Src where
  | station (turn : Fin 4) (s : Q6StructuralState.State) (b : Bool) (k : ℕ)
      (hk : k < (R5StarQ6StationRoute.route s b).length)
  | reset (turn : Fin 4) (r : Q6StructuralWorkingReset.ResetRole)
  | ret (turn : Fin 4) (r : Q6StructuralReturn.Role)
  | seal (turn : Fin 4) (r : Q6StructuralSealLN.Role)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .station turn s b k hk =>
      R5StarQ6StationContact.frameTile turn ((R5StarQ6StationRoute.route s b)[k]'hk).2
  | .reset turn r => R5StarQ6WorkingResetContact.frameRole turn r
  | .ret turn r => R5StarQ6PeriodicReturnContact.frameRole turn r
  | .seal turn r => R5StarQ6SealReceivers.frameRole turn r

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .station turn s b k _ => turnJ turn (R5StarQ6StationRoute.inDir s b k)
  | .reset turn r => turnJ turn (R5StarQ6WorkingResetContact.roleIn r)
  | .ret turn r => turnJ turn (R5StarQ6PeriodicReturnContact.roleIn r)
  | .seal turn r => turnJ turn (P5TRouteChainTyped.sealInF r)

theorem tileRaw_station (turn : Fin 4) (s : Q6StructuralState.State) (b : Bool) (k : ℕ)
    (hk : k < (R5StarQ6StationRoute.route s b).length) :
    tileRaw (.station turn s b k hk) =
      R5StarQ6StationContact.frameTile turn ((R5StarQ6StationRoute.route s b)[k]'hk).2 := rfl

theorem tileRaw_reset (turn : Fin 4) (r : Q6StructuralWorkingReset.ResetRole) :
    tileRaw (.reset turn r) = R5StarQ6WorkingResetContact.frameRole turn r := rfl

theorem tileRaw_ret (turn : Fin 4) (r : Q6StructuralReturn.Role) :
    tileRaw (.ret turn r) = R5StarQ6PeriodicReturnContact.frameRole turn r := rfl

theorem tileRaw_seal (turn : Fin 4) (r : Q6StructuralSealLN.Role) :
    tileRaw (.seal turn r) = R5StarQ6SealReceivers.frameRole turn r := rfl

theorem input_station (turn : Fin 4) (s : Q6StructuralState.State) (b : Bool) (k : ℕ)
    (hk : k < (R5StarQ6StationRoute.route s b).length) :
    input (.station turn s b k hk) = turnJ turn (R5StarQ6StationRoute.inDir s b k) := rfl

theorem input_reset (turn : Fin 4) (r : Q6StructuralWorkingReset.ResetRole) :
    input (.reset turn r) = turnJ turn (R5StarQ6WorkingResetContact.roleIn r) := rfl

theorem input_ret (turn : Fin 4) (r : Q6StructuralReturn.Role) :
    input (.ret turn r) = turnJ turn (R5StarQ6PeriodicReturnContact.roleIn r) := rfl

theorem input_seal (turn : Fin 4) (r : Q6StructuralSealLN.Role) :
    input (.seal turn r) = turnJ turn (P5TRouteChainTyped.sealInF r) := rfl

/-! ## Inputs are nonblank -/

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station turn s b k hk => by
      simp only [tileRaw, input, R5StarQ6StationContact.frameTile_face]
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (R5StarQ6StationRoute.in_face s b k hk)
      rw [hl]; rfl
  | .reset turn (.inl ⟨p, i⟩) => by
      simp only [tileRaw, input, R5StarQ6WorkingResetContact.frameRole, tile_face,
        R5StarQ6WorkingResetContact.roleIn, Q6StructuralWorkingReset.faces,
        WorkingResetGeometry.resetTile_incoming]
      rfl
  | .reset turn (.inr first) => by
      simp [tileRaw, input, R5StarQ6WorkingResetContact.frameRole, tile_face,
        R5StarQ6WorkingResetContact.roleIn, Q6StructuralWorkingReset.faces,
        Q6StructuralWorkingReset.resetFork]
  | .ret turn r => by
      simp only [tileRaw, input, R5StarQ6PeriodicReturnContact.frameRole, tile_face,
        Q6StructuralReturn.faces, Q6StructuralReturn.facesWith]
      cases r with
      | entrance i =>
          simp [Q6StructuralReturn.typedFaces, R5StarQ6PeriodicReturnContact.roleIn,
            R5StarQ6PeriodicReturnContact.entrance_eq, Q6StructuralReturn.tile2]
      | fork =>
          simp [Q6StructuralReturn.typedFaces, R5StarQ6PeriodicReturnContact.roleIn,
            Q6StructuralReturn.forkTile]
      | middle i =>
          simp [Q6StructuralReturn.typedFaces, R5StarQ6PeriodicReturnContact.roleIn,
            R5StarQ6PeriodicReturnContact.middle_eq, Q6StructuralReturn.tile2]
      | terminal i =>
          simp [Q6StructuralReturn.typedFaces, R5StarQ6PeriodicReturnContact.roleIn,
            R5StarQ6PeriodicReturnContact.terminal_eq, Q6StructuralReturn.tile2]
  | .seal turn r => by
      simp only [tileRaw, input, R5StarQ6SealReceivers.frameRole, tile_face,
        R5StarQ6SealReceivers.input_face]
      rfl

/-! ## Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station turn s b k hk => by
      rw [tileRaw_station]; exact R5StarQ6StationContact.frame_mem_star turn s b k hk
  | .reset turn r => by rw [tileRaw_reset]; exact R5StarQ6WorkingResetContact.frame_mem_star turn r
  | .ret turn r => by rw [tileRaw_ret]; exact R5StarQ6PeriodicReturnContact.frame_mem_star turn r
  | .seal turn r => by rw [tileRaw_seal]; exact R5StarQ6SealReceivers.frame_mem_star turn r

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## The cone cases -/

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- Odd stations: the done-fork child is the working-reset head, a reset source with input `ym`. -/
theorem station_case (turn : Fin 4) (s : Q6StructuralState.State) (b : Bool) (k : ℕ)
    (hk : k < (R5StarQ6StationRoute.route s b).length) : Case (.station turn s b k hk) := by
  intro u e hu hpos
  rcases R5StarQ6StationContact.positive_contact turn s b k hk u e hu hpos with
    h | ⟨s', b', k', hk', hx, hd⟩ | ⟨-, hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.station turn s' b' k' hk', ?_, ?_⟩
    · rw [tileRaw_station]; exact hx.symm
    · rw [input_station]; exact hd.symm
  · refine Or.inr ⟨.reset turn (.inl ⟨.tail, ⟨0, by decide⟩⟩), ?_, ?_⟩
    · rw [tileRaw_reset]; exact hx.symm
    · rw [input_reset, hd]
      exact congrArg (turnJ turn) (by decide)

/-- Working reset: the last head tile's child is the periodic-return entrance, input `zp`. -/
theorem reset_case (turn : Fin 4) (r : Q6StructuralWorkingReset.ResetRole) :
    Case (.reset turn r) := by
  intro u e hu hpos
  rcases R5StarQ6WorkingResetContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.reset turn r', ?_, ?_⟩
    · rw [tileRaw_reset]; exact hx.symm
    · rw [input_reset]; exact hd.symm
  · refine Or.inr ⟨.ret turn (.entrance ⟨0, by decide⟩), ?_, ?_⟩
    · rw [tileRaw_ret]; exact hx.symm
    · rw [input_ret, hd]; rfl

/-- Periodic return: the terminal child is the first retained seal cap, input `xp`. -/
theorem return_case (turn : Fin 4) (r : Q6StructuralReturn.Role) : Case (.ret turn r) := by
  intro u e hu hpos
  rcases R5StarQ6PeriodicReturnContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.ret turn r', ?_, ?_⟩
    · rw [tileRaw_ret]; exact hx.symm
    · rw [input_ret]; exact hd.symm
  · refine Or.inr ⟨.seal turn (.cap SealDirectReturn.capZero), ?_, ?_⟩
    · rw [tileRaw_seal]; exact hx.symm
    · rw [input_seal, hd]; rfl

end Tile.Section4.Round3.R5StarOrientationOddCore

#print axioms Tile.Section4.Round3.R5StarOrientationOddCore.hin
#print axioms Tile.Section4.Round3.R5StarOrientationOddCore.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationOddCore.station_case
#print axioms Tile.Section4.Round3.R5StarOrientationOddCore.reset_case
#print axioms Tile.Section4.Round3.R5StarOrientationOddCore.return_case
