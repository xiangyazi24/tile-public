/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.RepresentationMacrostep

@[expose] public section


/-!
# Choosing the normal form

`Macrostep` carries a free predicate `quiescent` and four fields that depend on
it: the seed is quiescent, one target step runs quiescent-to-quiescent,
quiescence survives an increasing union, and every realization has a quiescent
core below it with the same decoded image.  The predicate is free, so the
choice is a design decision, and the four fields pull in different directions.

The paper does not make the choice.  It has terminal assemblies (paper Section
2.2) and it speaks of individual probes and output paths *halting*,
*terminating* and being *complete*, but it never defines "no growth is in
flight anywhere", and Section 4 has no macrostep-endpoint notion at all.

The obvious candidate -- *locally settled*, meaning no attachment is enabled
inside an already-active macroblock -- fails, and it fails on a field that is
easy to overlook.  `CanonicalReseedInvariant.interval_core` asks for a core
*below* a realization whose decoded image is already the **later** target
assembly.  Section 4.2.5 fixes the represented tile as soon as the selection
row completes and then continues with substantial output-layer work, so at the
moment a supertile commits, the state is not locally settled and every locally
settled state carrying that commit lies strictly **above** it.  No core below
it can exist.  Running to completion produces an extension, not a core.

`FullyDecoded` is the choice that survives.  It asks only that every occupied
macroblock decode -- nothing about being finished.  Three things follow at
once, and they are the content of this file.

* It implies confinement, hence clean mapping, with the identity witness.
* It passes to increasing unions with no side condition, because both halves
  are monotone: a block occupied in the limit is occupied at a finite stage,
  and a decoded block stays decoded by validity.  That is exactly the field
  `quiescent_limit`, and it is where *locally settled* would have failed too,
  since "nothing is enabled" is anti-monotone.
* An origin-pinned seed whose origin block decodes is fully decoded, which is
  the field `seed_quiescent` from the field `seed_decodes`.

What it does **not** settle is the other two fields, and the residual is now
sharp.  `oneStep_progress` asks for a finite production that ends with the new
macroblock decoded and no other block newly occupied-and-undecoded, which the
construction can arrange by stopping right after the selection row completes.
`core_projection` asks for the erasure of the undecoded blocks of a realization
to be producible from the source and to reproduce the realization; the erasure
has the right decoded image and is fully decoded by construction, so what is
owed is the two production facts, not the normal form.
-/

set_option autoImplicit false

namespace Tile
namespace Blocks

/-! ## 1. The predicate -/

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Every occupied macroblock decodes.

Strictly stronger than `Representation.SupportConfined`, which allows a block
to be backed by a neighbour, and incomparable with any notion of being
finished: a fully decoded state may still have every one of its supertiles
growing. -/
def Representation.FullyDecoded
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  ∀ p, OccupiedBlock scale simulator p →
    ∃ y : Geometry.Position targetDim, slice.embed y = p ∧
      y ∈ (R.represented slice simulator).support

namespace Representation

variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}

/-- A fully decoded state is confined: each occupied block is backed by itself. -/
theorem FullyDecoded.supportConfined (h : R.FullyDecoded slice simulator) :
    R.SupportConfined slice simulator := by
  intro p hp
  obtain ⟨y, hy, hmem⟩ := h p hp
  exact ⟨y, hmem, hy ▸ WithinOneFace.refl p⟩

/-- Hence clean. -/
theorem FullyDecoded.mapsCleanly (h : R.FullyDecoded slice simulator) :
    R.MapsCleanly slice simulator :=
  h.supportConfined.mapsCleanly

/-- **Full decoding survives an increasing union.**  Both halves are monotone,
so no side condition is needed -- in particular no finiteness, no schedule and
no bound on the chain. -/
theorem fullyDecoded_limit
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (hstage : ∀ n, R.FullyDecoded slice (chain.state n)) :
    R.FullyDecoded slice chain.limit := by
  intro p hp
  obtain ⟨n, hn⟩ := (occupiedBlock_limit_iff chain p).mp hp
  obtain ⟨y, hy, hmem⟩ := hstage n p hn
  refine ⟨y, hy, ?_⟩
  obtain ⟨t, ht⟩ := (R.mem_represented_support_iff slice (chain.state n) y).mp hmem
  exact (R.mem_represented_support_iff slice chain.limit y).mpr
    ⟨t, R.decode_mono (extract_mono scale (chain.stage_le_limit n) (slice.embed y)) ht⟩

/-- **An origin-pinned seed is fully decoded once its origin block decodes.**
This is `seed_quiescent` from `seed_decodes`. -/
theorem fullyDecoded_of_originPinned
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (horigin : OriginPinned scale simulator)
    (horiginRepresented :
      (Geometry.Position.origin : Geometry.Position targetDim) ∈
        (R.represented slice simulator).support) :
    R.FullyDecoded slice simulator := by
  intro p hp
  refine ⟨Geometry.Position.origin, ?_, horiginRepresented⟩
  rw [SliceEmbedding.embed_origin]
  exact (horigin p hp).symm

end Representation

end Blocks

/-! ## 2. The two fields it discharges -/

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

/-- **`quiescent_limit` for the fully decoded normal form.**  Exactly the field
of `Macrostep`, with the block chain's boundaries as the stages. -/
theorem fullyDecoded_quiescent_limit
    {initial : S.State} (chain : S.FiniteBlockChain initial)
    (hstage : ∀ n, R.FullyDecoded slice (chain.boundary n).1)
    (finish : S.State) (hfinish : finish.1 = chain.limitRaw) :
    R.FullyDecoded slice finish.1 := by
  rw [hfinish]
  exact Blocks.Representation.fullyDecoded_limit R slice chain.toOmegaChain hstage

/-- **`seed_quiescent` for the fully decoded normal form**, from an
origin-pinned seed and a decoded origin block. -/
theorem fullyDecoded_seed
    (horigin : Blocks.OriginPinned scale S.seed)
    (horiginRepresented :
      (Geometry.Position.origin : Geometry.Position targetDim) ∈
        (R.represented slice S.seed).support) :
    R.FullyDecoded slice S.seed :=
  Blocks.Representation.fullyDecoded_of_originPinned R slice horigin horiginRepresented

/-- The same from the certificate's own `seed_decodes` field, when the target
seed occupies the origin. -/
theorem fullyDecoded_seed_of_decodes
    {target : System targetDim TargetLabel}
    (horigin : Blocks.OriginPinned scale S.seed)
    (hdecodes : R.represented slice S.seed = target.seed)
    (horiginTarget :
      (Geometry.Position.origin : Geometry.Position targetDim) ∈ target.seed.support) :
    R.FullyDecoded slice S.seed := by
  refine fullyDecoded_seed horigin ?_
  rw [hdecodes]
  exact horiginTarget

end Simulation
end Tile

namespace Tile
#check Blocks.Representation.FullyDecoded
#check Blocks.Representation.FullyDecoded.mapsCleanly
#check Blocks.Representation.fullyDecoded_limit
#check Simulation.fullyDecoded_quiescent_limit
#check Simulation.fullyDecoded_seed_of_decodes

#print axioms Blocks.Representation.FullyDecoded.supportConfined
#print axioms Blocks.Representation.fullyDecoded_limit
#print axioms Blocks.Representation.fullyDecoded_of_originPinned
#print axioms Simulation.fullyDecoded_quiescent_limit
#print axioms Simulation.fullyDecoded_seed_of_decodes
end Tile
