/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarProgramSerialization
import Tile.Section4.Round3.R5NativeSeedPrimrec
import Tile.Simulation.ExecutableCompiler

/-!
# An executable compiler for singleton-seed temperature-one targets

`compileSingleton code` emits the native scale, the native seed list
(`R5NativeSeedRaw.nativeSeedRaw`) and the complete decoder table
(`R5StarProgramSerialization.decoderRows`), all primitive recursive in the
code.  For every valid temperature-one target with a singleton seed the
emitted program is adequate: its seed list is the installed native seed, so its
initialized system is the installed simulator, whose canonical certificate
simulates the target; the table decodes as the installed prime decoder on
every platform content.

This is the singleton case of Theorem 1.3 (computable form).  Finite seeds
reduce to it through `CanonicalSingletonRoot.rootCode` and a minimal
reseeding search (not part of this module).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSingletonCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.R5StarProgramSerialization
open Tile.Section4.Round3.R5NativeSeedRaw (nativeSeedRaw program_seed_eq_raw)
open Tile.Section4.Round3.R5NativeSeedPrimrec (nativeSeedRaw_primrec)
open Tile.Section4.U4

attribute [local irreducible] ScaleR5.widths ScaleR5.pitch R5StarPlatform.tileIndex
  Inventory.stock R5Inventory.r5Inventory P5SeamRepair.r5InventorySeam
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N

/-- The emitted program of a target code. -/
noncomputable def compileSingleton (code : CanonicalTargetCode 2) : ProgramData :=
  ⟨R5StarExecutableScale.scalePred code, nativeSeedRaw code, decoderRows code⟩

theorem compileSingleton_primrec : Primrec compileSingleton := by
  have h : Primrec (fun p : ℕ × List SeedPlacementCode × List (Option ℕ) =>
      (⟨p.1, p.2.1, p.2.2⟩ : ProgramData)) :=
    Primrec.of_equiv_symm (e := ProgramData.equivData)
  exact (h.comp (Primrec.pair R5StarExecutableScale.scalePred_primrec
    (Primrec.pair nativeSeedRaw_primrec decoderRows_primrec))).of_eq fun _ => rfl

theorem compileSingleton_computable : Computable compileSingleton :=
  compileSingleton_primrec.to_comp

/-- Row outputs of a valid singleton code are in range. -/
theorem row_lt (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (rank i : ℕ)
    (h : R5StarExecutableDecoder.row code rank = some i) : i < code.tiles.length := by
  have hseedlt : R5StarExecutableDecoder.seedId code < code.tiles.length := by
    rw [R5StarExecutableDecoder.seedId_eq code hseed]
    exact hcode.tileId_lt _ (List.getElem_mem _)
  rcases decodeRank_out _ _ _ _ h with h' | h'
  · rw [h']; exact hseedlt
  · exact h'

/-- **Adequacy of the emitted program for singleton-seed targets.** -/
theorem compileSingleton_correct (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    ProgramAdequate R5StarPlatform.platform R5StarPlatform.tileIndex 1 Nat.one_pos
      Paper.GridLayout.slice code hcode (compileSingleton code) := by
  let D := R5StarConstruction.codeData code hcode hseed 0 []
  have hseedEq : D.program.seed = (compileSingleton code).seed :=
    program_seed_eq_raw code hcode hseed 0 []
  have hvalid : (compileSingleton code).SeedValid R5StarPlatform.tileIndex 1 :=
    ProgramData.SeedValid.transport R5StarPlatform.tileIndex
      (R5StarConstruction.seed_valid code hcode hseed 0 []) hseedEq
      (ProgramData.decodeSeed_eq_of_seed_eq R5StarPlatform.tileIndex hseedEq)
  have hsys : (compileSingleton code).system R5StarPlatform.tileIndex 1 Nat.one_pos hvalid =
      R5StarHistory.simulator code hcode hseed :=
    (system_eq_of_seed_eq 1 Nat.one_pos hvalid
      (R5StarConstruction.seed_valid code hcode hseed 0 []) hseedEq.symm)
  have hsim : Simulates (R5StarHistory.representation code hcode hseed) Paper.GridLayout.slice
      ((compileSingleton code).system R5StarPlatform.tileIndex 1 Nat.one_pos hvalid)
      (code.system hcode) := by
    rw [hsys]
    exact (R5StarCanonicalCertificate.certificate code hcode h1 hseed).simulates
  have hs : (compileSingleton code).scale = ReprR5.blockScale code.tiles.length :=
    scale_eq code (compileSingleton code) rfl
  have hrows : (compileSingleton code).decoder = ProgramData.rowsOf R5StarPlatform.tileIndex
      (ReprR5.blockScale code.tiles.length) (R5StarExecutableDecoder.row code) := rfl
  have hagree : ∀ B : Blocks.Content 3 (ReprR5.blockScale code.tiles.length)
      (TileType 3 (GluePort String)), UsesOnly R5StarPlatform.platform.tileSet B →
      ProgramData.decodeOutput code (R5StarExecutableDecoder.row code
        (R5StarPlatform.tileIndex.blockRank (ReprR5.blockScale code.tiles.length) B)) =
        (R5StarHistory.representation code hcode hseed).decode B :=
    fun B hB => R5StarExecutableDecoder.decodeRank_native code B hB hcode hseed
  exact ProgramData.programAdequate_of_rows (compileSingleton code) R5StarPlatform.tileIndex 1
    Nat.one_pos Paper.GridLayout.slice code hcode (R5StarExecutableDecoder.row code)
    hs hrows (row_lt code hcode hseed) (R5StarHistory.representation code hcode hseed)
    hagree hvalid hsim

/-- **The executable compiler for singleton-seed temperature-one targets.** -/
noncomputable def R5StarSingletonExecutableCompiler :
    ExecutableCompiler R5StarPlatform.platform R5StarPlatform.tileIndex 1 Nat.one_pos
      Paper.GridLayout.slice
      (fun code => code.temperature = 1 ∧ code.seed.length = 1) where
  compile := compileSingleton
  compile_computable := compileSingleton_computable
  correct := fun code h hcode => compileSingleton_correct code hcode h.1 h.2

#print axioms compileSingleton_primrec
#print axioms compileSingleton_correct
#print axioms R5StarSingletonExecutableCompiler

end Tile.Section4.Round3.R5StarSingletonCompiler
