/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.BitReader.Modes

/-!
# The enlarged chain system: reader roles plus downstream collectors

**Certified reimplementation, not a transcription** (`UNDERSTANDING.md:1111`).
The paper is cited only for the read-write architecture in which an output
region of one gadget may overlap a neighbour's reading region
(`T1IU.txt:1154-1156`); it supplies neither these coordinates nor the
composition theorem built on them.

## Why a new `System` rather than a reused one

`System.State` is a subtype whose property mentions `S.tileSet`, and
`System.CanAttach` quantifies over that same inventory. Enlarging the inventory
therefore produces a genuinely different type of state and a genuinely
different attachment relation. Nothing may silently carry a certificate from
the ten-tile reader system into this twelve-tile one; `Obstruction.lean` proves
that the carry is not merely unproved but false.

What *does* transport is a single legal assembly, because `UsesOnly` is
monotone in the inventory. `stateEmbed` is that transport and is the only
bridge offered here. It moves states, never conclusions.

## The two collector roles

A collector is one cell carrying one glue on its `-x` face. It consumes an
output the reader exposes on a `+x` face, so it can attach only at the mate of
that face, and only once the output tile is present. No new glue identity is
introduced: the collectors reuse `OD` and `OU`, which is what makes the handoff
a real seam rather than a private channel.
-/

namespace Tile
namespace Gadgets
namespace BitReaderChain

open Tile.ATAM
open Tile.Checker
open Tile.Gadgets.BitReader

/-! ## 1. Inventory monotonicity, the one legitimate transport -/

/-- Using only a smaller inventory is using only a larger one. This is the
only sense in which anything from the reader system is reused here. -/
theorem usesOnly_mono {inv inv' : Finset (TileType 3 (GluePort Glue))}
    (hsub : inv ⊆ inv') {A : RawAssembly 3 (GluePort Glue)}
    (h : UsesOnly inv A) : UsesOnly inv' A :=
  fun p tile hp => hsub (h p tile hp)

/-! ## 2. The collector role -/

/-- The single-cell collector, parameterised by the upstream output glue it
consumes. Its only glue faces `-x`, so it bonds to whatever exposes that glue
on the `+x` face of the cell to its west, and to nothing else. -/
def collectorTile (g : Glue) : TileType 3 (GluePort Glue) := fun e =>
  if e = xm then some g else none

/-- The collector for the down branch, consuming `OD`. -/
def downCollectorTile : TileType 3 (GluePort Glue) := collectorTile .OD

/-- The collector for the up branch, consuming `OU`. -/
def upCollectorTile : TileType 3 (GluePort Glue) := collectorTile .OU

theorem downCollectorTile_ne_upCollectorTile :
    downCollectorTile ≠ upCollectorTile := by decide

/-- Neither collector is already a reader tile, so the inventory really grows.
Without this the whole obstruction could be an artefact of a duplicate. -/
theorem downCollectorTile_notMem_tileSet : downCollectorTile ∉ tileSet := by
  decide

theorem upCollectorTile_notMem_tileSet : upCollectorTile ∉ tileSet := by
  decide

/-! ## 3. The enlarged system -/

/-- The twelve-tile inventory: the ten reader tiles and the two collectors. -/
def chainTileSet : Finset (TileType 3 (GluePort Glue)) :=
  insert downCollectorTile (insert upCollectorTile tileSet)

theorem card_chainTileSet : chainTileSet.card = 12 := by decide

theorem tileSet_subset_chainTileSet : tileSet ⊆ chainTileSet := by
  intro t ht
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)

theorem downCollectorTile_mem_chainTileSet :
    downCollectorTile ∈ chainTileSet := Finset.mem_insert_self _ _

theorem upCollectorTile_mem_chainTileSet :
    upCollectorTile ∈ chainTileSet :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem rawSeed_chainUsesOnly : UsesOnly chainTileSet rawSeed :=
  usesOnly_mono tileSet_subset_chainTileSet rawSeed_usesOnly

/-- The enlarged temperature-one system. Same glue physics, same seed, same
temperature as the reader system; only the inventory differs. -/
def chainSystem : System 3 Glue where
  glue := gluePhysics
  tileSet := chainTileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := rawSeed_finite
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_chainUsesOnly
  seed_stable := rawSeed_stable

@[simp] theorem chainSystem_temperature : chainSystem.temperature = 1 := rfl
@[simp] theorem chainSystem_tileSet : chainSystem.tileSet = chainTileSet := rfl
@[simp] theorem chainSystem_glue : chainSystem.glue = gluePhysics := rfl

/-- The two systems really are different systems: the enlarged inventory is a
strict superset. -/
theorem chainTileSet_ne_tileSet : chainTileSet ≠ tileSet := by
  intro h
  exact downCollectorTile_notMem_tileSet (h ▸ downCollectorTile_mem_chainTileSet)

/-! ## 4. The state transport, and nothing more -/

/-- A legal reader state is a legal state of the enlarged system. Stability and
assembly are untouched because temperature and glue physics are unchanged; only
the inventory obligation has to be weakened, and `usesOnly_mono` does that.

This transports *states*. It transports no safety conclusion, and
`Obstruction.lean` shows why no such transport can exist. -/
def stateEmbed (st : system.State) : chainSystem.State :=
  ⟨st.1, usesOnly_mono tileSet_subset_chainTileSet st.2.1, st.2.2.1, st.2.2.2⟩

@[simp] theorem stateEmbed_val (st : system.State) :
    (stateEmbed st : RawAssembly 3 (GluePort Glue)) =
      (st : RawAssembly 3 (GluePort Glue)) := rfl

/-- Transport is injective on the underlying assembly, so it does not conflate
distinct reader states. -/
theorem stateEmbed_injective : Function.Injective stateEmbed := by
  intro a b h
  refine Subtype.ext ?_
  exact congrArg (fun st : chainSystem.State => st.1) h

end BitReaderChain
end Gadgets
end Tile
