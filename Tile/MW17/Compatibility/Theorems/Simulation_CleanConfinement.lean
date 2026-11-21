/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CleanConfinement

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Blocks.Representation
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}

def SupportConfined.mw17Signature_mapsCleanly (h : R.SupportConfined slice simulator) : Prop :=
    R.MapsCleanly slice simulator
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}

def SupportConfined.mw17Signature_nearRepresented_blockIndex
    (h : R.SupportConfined slice simulator)
    {cell : Geometry.Position simulatorDim} (hcell : cell ∈ simulator.support) : Prop :=
    NearRepresented slice (R.represented slice simulator)
      (blockIndex scale cell)
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}

def mw17Signature_supportConfined_of_forall_mem_support
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hbacked : ∀ cell ∈ simulator.support,
      NearRepresented slice (R.represented slice simulator)
        (blockIndex scale cell)) : Prop :=
    R.SupportConfined slice simulator
end
end Tile.Blocks.Representation

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_nearRepresented_of_withinOneFace_of_decode
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {p : Geometry.Position simulatorDim} {q : Geometry.Position targetDim}
    {target : targetTile}
    (hdecode : R.decode (extract scale simulator (slice.embed q)) = some target)
    (hnear : WithinOneFace p (slice.embed q)) : Prop :=
    NearRepresented slice (R.represented slice simulator) p
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_nearRepresented_self_of_decode
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    {q : Geometry.Position targetDim} {target : targetTile}
    (hdecode : R.decode (extract scale simulator (slice.embed q)) = some target) : Prop :=
    NearRepresented slice (R.represented slice simulator) (slice.embed q)
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def NearRepresented.mw17Signature_mono_represented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (hnear : NearRepresented slice (R.represented slice small) p) : Prop :=
    NearRepresented slice (R.represented slice large) p
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def CommitFamily.mw17Signature_nearRepresented_of_committedId
    {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
    {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (targetDim : ℕ) (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) SimulatorTile)
    {p : Geometry.Position simulatorDim} {q : Geometry.Position targetDim}
    {layout : Layout} {id : Fin family.targetCount}
    (hcommitted :
      family.CommittedId (extract scale simulator (slice.embed q)) layout id)
    (hnear : WithinOneFace p (slice.embed q)) : Prop :=
    NearRepresented slice
      ((family.toRepresentation targetDim).represented slice simulator) p
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def SliceEmbedding.mw17Signature_embed_origin
    (slice : SliceEmbedding targetDim simulatorDim) : Prop :=
    slice.embed (Geometry.Position.origin : Geometry.Position targetDim) =
      (Geometry.Position.origin : Geometry.Position simulatorDim)
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def Representation.mw17Signature_supportConfined_of_originPinned_of_nearRepresented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (horigin : OriginPinned scale simulator)
    (hnear : NearRepresented slice (R.represented slice simulator)
      (Geometry.Position.origin : Geometry.Position simulatorDim)) : Prop :=
    R.SupportConfined slice simulator
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def Representation.mw17Signature_supportConfined_of_originPinned
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (horigin : OriginPinned scale simulator)
    (horiginRepresented :
      (Geometry.Position.origin : Geometry.Position targetDim) ∈
        (R.represented slice simulator).support) : Prop :=
    R.SupportConfined slice simulator
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def Representation.mw17Signature_supportConfined_of_isSubconfiguration
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hsmall : R.SupportConfined slice small)
    (hfresh : ∀ p, OccupiedBlock scale large p → ¬OccupiedBlock scale small p →
      NearRepresented slice (R.represented slice large) p) : Prop :=
    R.SupportConfined slice large
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def Representation.mw17Signature_supportConfined_place
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {cell : Geometry.Position simulatorDim} {tile : simulatorTile}
    (hfree : Configuration.Vacant simulator cell)
    (hbefore : R.SupportConfined slice simulator)
    (hfresh : ¬OccupiedBlock scale simulator (blockIndex scale cell) →
      NearRepresented slice (R.represented slice (simulator.place cell tile))
        (blockIndex scale cell)) : Prop :=
    R.SupportConfined slice (simulator.place cell tile)
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def Representation.mw17Signature_supportConfined_limit
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (hstage : ∀ n, R.SupportConfined slice (chain.state n)) : Prop :=
    R.SupportConfined slice chain.limit
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def Representation.mw17Signature_finite_support_of_supportConfined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hconfined : R.SupportConfined slice simulator)
    (hfinite : (R.represented slice simulator).support.Finite) : Prop :=
    simulator.support.Finite
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
variable {bigTile smallTile : Type*}

def mw17Signature_extract_of_map
    (f : bigTile → smallTile)
    (big : Configuration (Geometry.Position simulatorDim) bigTile)
    (small : Configuration (Geometry.Position simulatorDim) smallTile)
    (hmap : ∀ cell, small cell = (big cell).map f)
    (p : Geometry.Position simulatorDim) (r : Offset simulatorDim scale) : Prop :=
    extract scale small p r = (extract scale big p r).map f
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
variable {bigTile smallTile : Type*}

def mw17Signature_occupiedBlock_of_map_iff
    (f : bigTile → smallTile)
    (big : Configuration (Geometry.Position simulatorDim) bigTile)
    (small : Configuration (Geometry.Position simulatorDim) smallTile)
    (hmap : ∀ cell, small cell = (big cell).map f)
    (p : Geometry.Position simulatorDim) : Prop :=
    OccupiedBlock scale small p ↔ OccupiedBlock scale big p
end
end Tile.Blocks

namespace Tile.Blocks
section
set_option autoImplicit false
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
variable {bigTile smallTile : Type*}

def mw17Signature_supportConfined_of_map_iff
    (Rbig : Representation simulatorDim targetDim scale bigTile targetTile)
    (Rsmall : Representation simulatorDim targetDim scale smallTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (f : bigTile → smallTile)
    (big : Configuration (Geometry.Position simulatorDim) bigTile)
    (small : Configuration (Geometry.Position simulatorDim) smallTile)
    (hmap : ∀ cell, small cell = (big cell).map f)
    (hdecode : ∀ q : Geometry.Position targetDim,
      Rbig.decode (extract scale big (slice.embed q)) =
        Rsmall.decode (extract scale small (slice.embed q))) : Prop :=
    Rbig.SupportConfined slice big ↔ Rsmall.SupportConfined slice small
end
end Tile.Blocks

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def FreshBlockBackedLegal.mw17Signature_freshBlockBacked
    (h : FreshBlockBackedLegal R slice S) : Prop := FreshBlockBacked R slice S
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_supportConfined_of_oneStep
    (hfresh : FreshBlockBacked R slice S)
    {before after : S.State}
    (hproducible : S.Producible before)
    (hbefore : R.SupportConfined slice before.1)
    (hstep : S.OneStep before after) : Prop :=
    R.SupportConfined slice after.1
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_supportConfined_of_finiteProduces
    (hfresh : FreshBlockBacked R slice S)
    (hseed : R.SupportConfined slice S.seed)
    {after : S.State}
    (hproduces : S.FiniteProduces S.seedState after) : Prop :=
    R.SupportConfined slice after.1
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_supportConfined_of_producible
    (hfresh : FreshBlockBacked R slice S)
    (hseed : R.SupportConfined slice S.seed)
    (source : S.State) (hsource : S.Producible source) : Prop :=
    R.SupportConfined slice source.1
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_mapsCleanly_of_producible
    (hfresh : FreshBlockBacked R slice S)
    (hseed : R.SupportConfined slice S.seed) : Prop :=
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_mapsCleanly_of_producible_of_originPinned_seed
    (hfresh : FreshBlockBacked R slice S)
    (horigin : Blocks.OriginPinned scale S.seed)
    (horiginRepresented :
      (Geometry.Position.origin : Geometry.Position targetDim) ∈
        (R.represented slice S.seed).support) : Prop :=
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def FreshBlockAdjacentToDecoded.mw17Signature_freshBlockBacked
    (h : FreshBlockAdjacentToDecoded R slice S) : Prop := FreshBlockBacked R slice S
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_supportConfined_seed_extendInventory
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel))) : Prop :=
    R.SupportConfined slice (S.extendInventory added).seed ↔
      R.SupportConfined slice S.seed
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def FreshBlockBackedLegal.mw17Signature_restrict
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    (h : FreshBlockBackedLegal R slice (S.extendInventory added)) : Prop :=
    FreshBlockBackedLegal R slice S
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_oneStep_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {before after : S.State} (h : S.OneStep before after) : Prop :=
    (S.extendInventory added).OneStep (S.liftState added before)
      (S.liftState added after)
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_finiteProduces_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {before after : S.State} (h : S.FiniteProduces before after) : Prop :=
    (S.extendInventory added).FiniteProduces (S.liftState added before)
      (S.liftState added after)
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_limitState_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {initial : S.State} (run : S.OmegaSequence initial) : Prop :=
    (omegaSequence_extendInventory S added run).limitState
        (S.extendInventory added) =
      S.liftState added (run.limitState S)
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def mw17Signature_producible_extendInventory
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    {state : S.State} (h : S.Producible state) : Prop :=
    (S.extendInventory added).Producible (S.liftState added state)
end
end Tile.Simulation

namespace Tile.Simulation
section
set_option autoImplicit false
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

def FreshBlockBacked.mw17Signature_restrict
    (S : System simulatorDim SimulatorLabel)
    (added : Finset (TileType simulatorDim (GluePort SimulatorLabel)))
    (h : FreshBlockBacked R slice (S.extendInventory added)) : Prop :=
    FreshBlockBacked R slice S
end
end Tile.Simulation

