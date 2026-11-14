/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSource
import Tile.Section4.Round3.R5SeedReceiptNative
import Tile.Section4.Round3.R5Q6NativeSpell

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarNativeSeedGate

open Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Round3.R5StarSource

/-- This is the source odd-HEAD LU, on *all six faces*, rather
than a replacement tile with just a matching public port. -/
private theorem odd_head_lu_spelling :
    Q6StructuralSpelling.physicalSpell
        (Q6StructuralReader.readerTile true .head true .lu) =
      R5SeedFirstAttach.firstReaderTile := by
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- Local source/stock seam: four frames, one specific gate and
one specific first LU. No search through any inventory. -/
theorem native_gate_odd_reader_port (j : Fin 4) :
    ∃ g : String,
      R5NativeKeyData.tdnGate j false Tile.Checker.TreeStock.zp = some g ∧
      (FrozenFrames.tile j
        (Q6StructuralSpelling.physicalSpell
          (Q6StructuralReader.readerTile true .head true .lu)))
        Tile.Checker.TreeStock.zm = some g := by
  refine ⟨FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, j),
    R5Q6NativeSpell.tdnGate_zp_false j, ?_⟩
  rw [odd_head_lu_spelling]
  simpa only [R5Q6NativeSpell.readerTile] using
    (R5Q6NativeSpell.readerTile_zm j)

/-- The position in SeedQ6Anchor is literally the native gate cell
of the side served by the supplied branch. -/
theorem seed_gate_position_eq
    (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) :
    seedQ6GatePosition code hseed branch =
      R5ServiceInstallLayout.gateCell code.tiles.length
        (nativeSeedInput code hseed).origin
        (MacroSeedR5Lane.sideIdx branch) := by
  exact
    (MacroSeedR5Valid.move_eq code.tiles.length
      (nativeSeedInput code hseed).origin branch
      (SeedColumns.gateCell
        (MacroSeedR5Lane.resOrigin code.tiles.length))).symm.trans
    (R5SeedInputsNative.gate_move code.tiles.length
      (nativeSeedInput code hseed).origin branch)

/-- An active compiled branch has the *full* parity-e native
TDN gate in the original repaired simulator's seed. -/
theorem active_gate_present
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (branch : Fin 4)
    (hactive : (nativeSeedInput code hseed).mask hcode branch = true) :
    (R5StarHistory.simulator code hcode hseed).seed
      (seedQ6GatePosition code hseed branch) =
        some (R5NativeKeyData.tdnGate
          (MacroSeedR5Lane.sideIdx branch) false) := by
  have hm :
      (nativeSeedInput code hseed).mask hcode
        (MacroSeedR5Lane.sideIdx (MacroSeedR5Lane.sideIdx branch)) =
          true := by
    simpa only [R5SeedInput.sideIdx_sideIdx] using hactive
  have hw : ∀ k : Fin 4,
      ((nativeSeedInput code hseed).words hcode k).length =
        ScaleR5.wordLengthR5 code.tiles.length :=
    (nativeSeedInput code hseed).words_length hcode
  have hp :=
    R5SeedReceiptNative.fullM_gate_present
      (n := code.tiles.length)
      (y0 := (nativeSeedInput code hseed).origin)
      (mask := (nativeSeedInput code hseed).mask hcode)
      (words := (nativeSeedInput code hseed).words hcode)
      (s := MacroSeedR5Lane.sideIdx branch) hw hm
  calc
    (R5StarHistory.simulator code hcode hseed).seed
        (seedQ6GatePosition code hseed branch) =
      (MacroSeedR5Valid.fullM R5SeedInventory.runtimeLabel
        code.tiles.length
        (nativeSeedInput code hseed).origin
        ((nativeSeedInput code hseed).mask hcode)
        ((nativeSeedInput code hseed).words hcode)).raw
        (seedQ6GatePosition code hseed branch) := by
          exact congrFun
            (R5StarConstruction.simulator_seed_raw
              code hcode hseed 0 [])
            (seedQ6GatePosition code hseed branch)
    _ = some (R5NativeKeyData.tdnGate
          (MacroSeedR5Lane.sideIdx branch) false) := by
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
    gateTile := R5NativeKeyData.tdnGate
      (MacroSeedR5Lane.sideIdx branch) false
    gate_present := active_gate_present code hcode hseed branch hactive
    gate_port := ?_
  }
  change ∃ g : String,
    R5NativeKeyData.tdnGate
      (MacroSeedR5Lane.sideIdx branch) false Tile.Checker.TreeStock.zp = some g ∧
    (FrozenFrames.tile (MacroSeedR5Lane.sideIdx branch)
      (Q6StructuralSpelling.physicalSpell
        (Q6StructuralReader.readerTile true .head true .lu)))
      Tile.Checker.TreeStock.zm = some g
  exact native_gate_odd_reader_port (MacroSeedR5Lane.sideIdx branch)

#print axioms seed_anchor_of_active
end Tile.Section4.Round3.R5StarNativeSeedGate
