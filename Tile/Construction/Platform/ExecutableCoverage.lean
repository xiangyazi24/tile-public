/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalCoverage
public import Tile.Simulation.ExecutableCompiler
public import Tile.Construction.Encoding.GridLayout
public import Tile.Construction.Platform.Platform

@[expose] public section


/-!
# Semantic coverage for an R5Star executable compiler

Every finite-seed temperature-one target in dimension two is covered,
up to relabeling, by a valid canonical code of temperature one.

An executable compiler for the fixed R5Star platform, tile numbering,
temperature and slice therefore yields pointwise universality for the
entire finite-seed target class, in every target-label universe.

Canonicalization is used only in the semantic coverage proof. This module
provides the coverage wrapper and the corollary that consumes a compiler.
-/

set_option autoImplicit false

namespace Tile.Construction.Platform.ExecutableCoverage

open Tile.Simulation

universe u

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Every finite-seed temperature-one target is the relabeling of a valid
canonical target code whose temperature is one. -/
theorem coversUpTo_finiteSeedTemperatureOne :
    CoversUpTo
      (fun code : CanonicalTargetCode 2 => code.temperature = 1)
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by
  intro target htarget
  have htemp :
      (CanonicalTargetCode.ofSystem target.system).temperature = 1 := by
    rw [CanonicalTargetCode.ofSystem_temperature]
    exact htarget.1
  exact ⟨CanonicalTargetCode.ofSystem target.system,
    CanonicalTargetCode.ofSystem_valid target.system, htemp,
    ⟨CanonicalTargetCode.relabelingOfSystem target.system⟩⟩

/-- Any executable compiler with the planned R5Star parameters yields
pointwise universality for all finite-seed temperature-one targets. -/
theorem pointwiseUniversalAt_of_compiler
    (compiler :
      ExecutableCompiler Tile.Construction.Platform.Platform.platform
          Tile.Construction.Platform.Platform.tileIndex
        1 Nat.one_pos Tile.Construction.Encoding.GridLayout.slice
        (fun code : CanonicalTargetCode 2 => code.temperature = 1)) :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  compiler.coversUpTo_pointwiseUniversalAt
    coversUpTo_finiteSeedTemperatureOne.{u}

#print axioms coversUpTo_finiteSeedTemperatureOne
#print axioms pointwiseUniversalAt_of_compiler

end Tile.Construction.Platform.ExecutableCoverage
