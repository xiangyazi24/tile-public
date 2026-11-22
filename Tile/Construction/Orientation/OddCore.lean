/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Cone
import Tile.Construction.Prefix.StationContact
import Tile.Construction.Prefix.WorkingResetContact
import Tile.Construction.Prefix.PeriodicReturnContact
import Tile.Construction.Prefix.SealReceivers

/-!
# Orientation cone, odd Q6 core: the source roles and their cone cases

The first block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`): the
odd Q6SER stations, the odd working reset, the odd periodic return and the retained odd seal, in
every installed frame `turn`.  Each role is given its certificate tile (`tile`, a
`PaperStatic.Tile`: U* membership and nonblankness from the family modules) and its designated input
(`input`, the family's own input face).

`Case s` is the `ConeLaw` clause of one source: a positive U* bond of `tile s` is on `input s`,
or the partner is the tile of a source `s'` whose input is the opposite face.  The family laws
`Tile.Construction.Prefix.StationContact.positive_contact`,
`Tile.Construction.Prefix.WorkingResetContact.positive_contact` and
`Tile.Construction.Prefix.PeriodicReturnContact.positive_contact` are translated into this form
(`station_case`, `reset_case`, `return_case`); their named children (the working-reset head on `ym`,
the periodic-return entrance on `zp`, the seal cap on `xp`) are sources of this block with exactly
those inputs.  `hin`: every input face is nonblank.

Not here: the seal case (its PROBE-launch output needs the PROBE receiver identification,
`Tile.Construction.Prefix.SealReceivers.positive_contact_internal` third branch) and the port-face
exclusion `hinOK`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The odd Q6 core sources: framed station occurrences, working-reset roles, periodic-return
roles and retained seal roles. -/
inductive Src where
  | station (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
      (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length)
  | reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
  | ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role)
  | seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role)

/-- The physical tile of a source. -/
noncomputable def tileRaw : Src → PhysicalTile 3 String
  | .station turn s b k hk =>
      Tile.Construction.Prefix.StationContact.frameTile turn
          ((Tile.Construction.Prefix.StationRoute.route s b)[k]'hk).2
  | .reset turn r => Tile.Construction.Prefix.WorkingResetContact.frameRole turn r
  | .ret turn r => Tile.Construction.Prefix.PeriodicReturnContact.frameRole turn r
  | .seal turn r => Tile.Construction.Prefix.SealReceivers.frameRole turn r

/-- The designated input face of a source. -/
noncomputable def input : Src → Direction 3
  | .station turn s b k _ => turnJ turn (Tile.Construction.Prefix.StationRoute.inDir s b k)
  | .reset turn r => turnJ turn (Tile.Construction.Prefix.WorkingResetContact.roleIn r)
  | .ret turn r => turnJ turn (Tile.Construction.Prefix.PeriodicReturnContact.roleIn r)
  | .seal turn r => turnJ turn (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF r)

theorem tileRaw_station (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
    tileRaw (.station turn s b k hk) =
      Tile.Construction.Prefix.StationContact.frameTile turn
          ((Tile.Construction.Prefix.StationRoute.route s b)[k]'hk).2 := rfl

theorem tileRaw_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    tileRaw (.reset turn r) = Tile.Construction.Prefix.WorkingResetContact.frameRole turn r := rfl

theorem tileRaw_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    tileRaw (.ret turn r) = Tile.Construction.Prefix.PeriodicReturnContact.frameRole turn r := rfl

theorem tileRaw_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    tileRaw (.seal turn r) = Tile.Construction.Prefix.SealReceivers.frameRole turn r := rfl

theorem input_station (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
    input (.station turn s b k hk) = turnJ turn (Tile.Construction.Prefix.StationRoute.inDir s b
        k) := by
  simp only [input]

theorem input_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    input (.reset turn r) = turnJ turn (Tile.Construction.Prefix.WorkingResetContact.roleIn r) := by
  simp only [input]

theorem input_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    input (.ret turn r) = turnJ turn (Tile.Construction.Prefix.PeriodicReturnContact.roleIn r) := by
  simp only [input]

theorem input_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    input (.seal turn r) = turnJ turn (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF
        r) := by
  simp only [input]

/-! ## Inputs are nonblank -/

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station turn s b k hk => by
      simp only [tileRaw, input, Tile.Construction.Prefix.StationContact.frameTile_face]
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (Tile.Construction.Prefix.StationRoute.in_face
          s b k hk)
      rw [hl]; rfl
  | .reset turn (.inl ⟨p, i⟩) => by
      simp only [tileRaw, input, Tile.Construction.Prefix.WorkingResetContact.frameRole, tile_face,
        Tile.Construction.Prefix.WorkingResetContact.roleIn,
            Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming]
      rfl
  | .reset turn (.inr first) => by
      simp [tileRaw, input, Tile.Construction.Prefix.WorkingResetContact.frameRole, tile_face,
        Tile.Construction.Prefix.WorkingResetContact.roleIn,
            Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork]
  | .ret turn r => by
      simp only [tileRaw, input, Tile.Construction.Prefix.PeriodicReturnContact.frameRole,
          tile_face,
        Tile.Construction.Prefix.Return.faces, Tile.Construction.Prefix.Return.facesWith]
      cases r with
      | entrance i =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.PeriodicReturnContact.entrance_eq,
                Tile.Construction.Prefix.Return.tile2]
      | fork =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.Return.forkTile]
      | middle i =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.PeriodicReturnContact.middle_eq,
                Tile.Construction.Prefix.Return.tile2]
      | terminal i =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.PeriodicReturnContact.terminal_eq,
                Tile.Construction.Prefix.Return.tile2]
  | .seal turn r => by
      simp only [tileRaw, input, Tile.Construction.Prefix.SealReceivers.frameRole, tile_face,
        Tile.Construction.Prefix.SealReceivers.input_face]
      rfl

/-! ## Every source tile is a nonblank U* tile -/

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station turn s b k hk => by
      rw [tileRaw_station]; exact Tile.Construction.Prefix.StationContact.frame_mem_star turn s b k
          hk
  | .reset turn r => by
                      rw [tileRaw_reset]; exact
                          Tile.Construction.Prefix.WorkingResetContact.frame_mem_star turn r
  | .ret turn r => by rw [tileRaw_ret]; exact
                          Tile.Construction.Prefix.PeriodicReturnContact.frame_mem_star turn r
  | .seal turn r => by
                      rw [tileRaw_seal]; exact Tile.Construction.Prefix.SealReceivers.frame_mem_star
                          turn r

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
noncomputable def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## The cone cases -/

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s'

/-- Odd stations: the done-fork child is the working-reset head, a reset source with input `ym`. -/
theorem station_case (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool) (k : ℕ)
    (hk : k < (Tile.Construction.Prefix.StationRoute.route s b).length) :
        Case (.station turn s b k hk) := by
  intro u e hu hpos
  rcases Tile.Construction.Prefix.StationContact.positive_contact turn s b k hk u e hu hpos with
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
theorem reset_case (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    Case (.reset turn r) := by
  intro u e hu hpos
  rcases Tile.Construction.Prefix.WorkingResetContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.reset turn r', ?_, ?_⟩
    · rw [tileRaw_reset]; exact hx.symm
    · rw [input_reset]; exact hd.symm
  · refine Or.inr ⟨.ret turn (.entrance ⟨0, by decide⟩), ?_, ?_⟩
    · rw [tileRaw_ret]; exact hx.symm
    · rw [input_ret, hd]; rfl

/-- Periodic return: the terminal child is the first retained seal cap, input `xp`. -/
theorem return_case (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    Case (.ret turn r) := by
  intro u e hu hpos
  rcases Tile.Construction.Prefix.PeriodicReturnContact.positive_contact turn r u e hu hpos with
    h | ⟨r', hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨.ret turn r', ?_, ?_⟩
    · rw [tileRaw_ret]; exact hx.symm
    · rw [input_ret]; exact hd.symm
  · refine Or.inr ⟨.seal turn (.cap Tile.Construction.Reset.SealDirectReturn.capZero), ?_, ?_⟩
    · rw [tileRaw_seal]; exact hx.symm
    · rw [input_seal, hd]; rfl

end Tile.Construction.Orientation.OddCore

#print axioms Tile.Construction.Orientation.OddCore.hin
#print axioms Tile.Construction.Orientation.OddCore.tile_mem
#print axioms Tile.Construction.Orientation.OddCore.station_case
#print axioms Tile.Construction.Orientation.OddCore.reset_case
#print axioms Tile.Construction.Orientation.OddCore.return_case
