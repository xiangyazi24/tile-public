/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.ProgramSerialization
import Tile.Construction.Native.SeedPrimrec
import Tile.Simulation.ExecutableCompiler

/-!
# An executable compiler for singleton-seed temperature-one targets

`compileSingleton code` emits the native scale, the native seed list
(`Tile.Construction.Native.SeedRaw.nativeSeedRaw`) and the complete decoder table
(`Tile.Construction.Native.ProgramSerialization.decoderRows`), all primitive recursive in the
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

namespace Tile.Construction.Native.SingletonCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.ProgramSerialization
open Tile.Construction.Native.SeedRaw (nativeSeedRaw program_seed_eq_raw)
open Tile.Construction.Native.SeedPrimrec (nativeSeedRaw_primrec)

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The emitted program of a target code. -/
noncomputable def compileSingleton (code : CanonicalTargetCode 2) : ProgramData :=
  ⟨Tile.Construction.Platform.ExecutableScale.scalePred code, nativeSeedRaw code, decoderRows code⟩

end Tile.Construction.Native.SingletonCompiler
