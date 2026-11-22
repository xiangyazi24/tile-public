/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.Source
import Tile.Construction.Seed.ReceiptNative
import Tile.Construction.Prefix.NativeSpell

set_option autoImplicit false

namespace Tile.Construction.Native.SeedGate

open Tile.Geometry Tile.Simulation
open Tile.Construction.Prefix.Source

/-- This is the source odd-HEAD LU, on *all six faces*, rather
than a replacement tile with just a matching public port. -/
private theorem odd_head_lu_spelling :
    Tile.Construction.Prefix.Spelling.physicalSpell
        (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu) =
      Tile.Construction.Seed.FirstAttach.firstReaderTile := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- Local source/stock seam: four frames, one specific gate and
one specific first LU. No search through any inventory. -/
theorem native_gate_odd_reader_port (j : Fin 4) :
    ∃ g : String,
      Tile.Construction.Native.KeyData.tdnGate j false Tile.Checker.TreeStock.zp = some g ∧
      (Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Prefix.Spelling.physicalSpell
          (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu)))
        Tile.Checker.TreeStock.zm = some g := by
  refine ⟨Tile.Construction.Family.F0TaggedCore.render
      (Tile.Construction.Prefix.NativeSpell.loHead, j),
    Tile.Construction.Prefix.NativeSpell.tdnGate_zp_false j, ?_⟩
  rw [odd_head_lu_spelling]
  simpa only [Tile.Construction.Prefix.NativeSpell.readerTile] using
    (Tile.Construction.Prefix.NativeSpell.readerTile_zm j)

/-- The position in SeedQ6Anchor is literally the native gate cell
of the side served by the supplied branch. -/
theorem seed_gate_position_eq
    (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) :
    seedQ6GatePosition code hseed branch =
      Tile.Construction.Model.ServiceInstallLayout.gateCell code.tiles.length
        (nativeSeedInput code hseed).origin
        (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) := by
  exact
    (Tile.Construction.Seed.MacroSeedValid.move_eq code.tiles.length
      (nativeSeedInput code hseed).origin branch
      (Tile.Construction.Seed.Columns.gateCell
        (Tile.Construction.Seed.MacroSeedLane.resOrigin code.tiles.length))).symm.trans
    (Tile.Construction.Seed.InputsNative.gate_move code.tiles.length
      (nativeSeedInput code hseed).origin branch)

/-- An active compiled branch has the *full* parity-e native
TDN gate in the original repaired simulator's seed. -/
theorem active_gate_present
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (branch : Fin 4)
    (hactive : (nativeSeedInput code hseed).mask hcode branch = true) :
    (Tile.Construction.Tower.History.simulator code hcode hseed).seed
      (seedQ6GatePosition code hseed branch) =
        some (Tile.Construction.Native.KeyData.tdnGate
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false) := by
  have hm :
      (nativeSeedInput code hseed).mask hcode
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (Tile.Construction.Seed.MacroSeedLane.sideIdx
            branch)) =
          true := by
    simpa only [Tile.Construction.Seed.Input.sideIdx_sideIdx] using hactive
  have hw : ∀ k : Fin 4,
      ((nativeSeedInput code hseed).words hcode k).length =
        Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length :=
    (nativeSeedInput code hseed).words_length hcode
  have hp :=
    Tile.Construction.Seed.ReceiptNative.fullM_gate_present
      (n := code.tiles.length)
      (y0 := (nativeSeedInput code hseed).origin)
      (mask := (nativeSeedInput code hseed).mask hcode)
      (words := (nativeSeedInput code hseed).words hcode)
      (s := Tile.Construction.Seed.MacroSeedLane.sideIdx branch) hw hm
  calc
    (Tile.Construction.Tower.History.simulator code hcode hseed).seed
        (seedQ6GatePosition code hseed branch) =
      (Tile.Construction.Seed.MacroSeedValid.fullM Tile.Construction.Seed.Inventory.runtimeLabel
        code.tiles.length
        (nativeSeedInput code hseed).origin
        ((nativeSeedInput code hseed).mask hcode)
        ((nativeSeedInput code hseed).words hcode)).raw
        (seedQ6GatePosition code hseed branch) := by
          exact congrFun
            (Tile.Construction.Platform.Construction.simulator_seed_raw
              code hcode hseed 0 [])
            (seedQ6GatePosition code hseed branch)
    _ = some (Tile.Construction.Native.KeyData.tdnGate
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false) := by
          rw [seed_gate_position_eq code hseed branch]
          exact hp

/-- Precisely the original M3 §4.2 anchor, requiring nothing
except activity of the chosen literal native branch. -/
noncomputable def seed_anchor_of_active
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (branch : Fin 4)
    (hactive : (nativeSeedInput code hseed).mask hcode branch = true) :
    SeedQ6Anchor code hcode hseed := by
  refine {
    branch := branch
    active := hactive
    gateTile := Tile.Construction.Native.KeyData.tdnGate
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false
    gate_present := active_gate_present code hcode hseed branch hactive
    gate_port := ?_
  }
  change ∃ g : String,
    Tile.Construction.Native.KeyData.tdnGate
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false Tile.Checker.TreeStock.zp =
          some g ∧
    (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
      (Tile.Construction.Prefix.Spelling.physicalSpell
        (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu)))
      Tile.Checker.TreeStock.zm = some g
  exact native_gate_odd_reader_port (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)

#print axioms seed_anchor_of_active
end Tile.Construction.Native.SeedGate
