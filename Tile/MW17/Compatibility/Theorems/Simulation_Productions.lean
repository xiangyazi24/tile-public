/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.Productions

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_rawProduces_of_produces (S : System d Label)
    {before after : S.State} (h : S.Produces before after) : Prop :=
    S.RawProduces before.1 after.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_rawProducible_of_producible (S : System d Label)
    {assembly : S.State} (h : S.Producible assembly) : Prop :=
    S.RawProducible assembly.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_rawTerminal_of_terminal (S : System d Label)
    {assembly : S.State} (hprod : S.Producible assembly)
    (hterminal : S.Terminal assembly) : Prop :=
    S.RawTerminal assembly.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_seed_rawProducible (S : System d Label) : Prop :=
    S.RawProducible S.seed
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_rawProduces_refl (S : System d Label) (assembly : S.State) : Prop :=
    S.RawProduces assembly.1 assembly.1
end
end Tile.ATAM.System

namespace Tile.Simulation.EquivalentProductions
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

def mw17Signature_image_sound (h : EquivalentProductions R slice simulator target)
    {source : simulator.State} (hsource : simulator.Producible source) : Prop :=
    target.RawProducible (R.represented slice source.1)
end
end Tile.Simulation.EquivalentProductions

namespace Tile.Simulation.EquivalentProductions
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

def mw17Signature_image_complete (h : EquivalentProductions R slice simulator target)
    {targetState : target.State} (htarget : target.Producible targetState) : Prop :=
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = targetState.1
end
end Tile.Simulation.EquivalentProductions

namespace Tile.Simulation.EquivalentProductions
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

def mw17Signature_productionCore (h : EquivalentProductions R slice simulator target) : Prop :=
    ProductionCore R slice simulator target
end
end Tile.Simulation.EquivalentProductions

namespace Tile.Simulation.EquivalentProductions
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

def mw17Signature_terminal_sound (h : EquivalentProductions R slice simulator target)
    {source : simulator.State} (hsource : simulator.Producible source)
    (hterminal : simulator.Terminal source) : Prop :=
    target.RawTerminal (R.represented slice source.1)
end
end Tile.Simulation.EquivalentProductions

namespace Tile.Simulation.EquivalentProductions
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

def mw17Signature_terminal_complete
    (h : EquivalentProductions R slice simulator target)
    {targetState : target.State} (htarget : target.Producible targetState)
    (hterminal : target.Terminal targetState) : Prop :=
    ∃ source : simulator.State,
      simulator.Producible source ∧ simulator.Terminal source ∧
        R.represented slice source.1 = targetState.1
end
end Tile.Simulation.EquivalentProductions

