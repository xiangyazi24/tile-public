/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Simulation.TilePlatform
section
open ATAM
universe u v
variable {d : ℕ} {Label : Type v} [DecidableEq Label]

def ProgramsAt.mw17Signature_temperatureOne {platform : TilePlatform d Label}
    {simulator : System d Label}
    (programmed : platform.ProgramsAt 1 simulator) : Prop :=
    simulator.TemperatureOne
end
end Tile.Simulation.TilePlatform

namespace Tile.Simulation
section
open ATAM
universe u v

def mw17Signature_finiteSeedTemperatureOneATAM_iff {d : ℕ}
    (target : PackedSystem.{u} d) : Prop :=
    FiniteSeedTemperatureOneATAM target ↔ TemperatureOneATAM target
end
end Tile.Simulation

namespace Tile.Simulation
section
open ATAM
universe u v

def mw17Signature_singletonSeedTemperatureOneATAM_subset_finiteSeed {d : ℕ}
    {target : PackedSystem.{u} d}
    (h : SingletonSeedTemperatureOneATAM target) : Prop :=
    FiniteSeedTemperatureOneATAM target
end
end Tile.Simulation

namespace Tile.Simulation
section
open ATAM
universe u v

def PointwiseUniversalAt.mw17Signature_mono
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {larger smaller : PackedSystem.{u} targetDim → Prop}
    (huniversal : PointwiseUniversalAt platform temperature slice larger)
    (hsub : ∀ target, smaller target → larger target) : Prop :=
    PointwiseUniversalAt platform temperature slice smaller
end
end Tile.Simulation

