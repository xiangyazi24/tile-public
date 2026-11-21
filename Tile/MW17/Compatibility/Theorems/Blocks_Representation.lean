/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Representation

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_represented_apply
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) : Prop :=
    R.represented slice simulator q =
      R.decode (extract scale simulator (slice.embed q))
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_decode_mono
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {small large : Content simulatorDim scale simulatorTile}
    {target : targetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hdecode : R.decode small = some target) : Prop :=
    R.decode large = some target
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_decode_eq_of_common_extension
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {left right joint : Content simulatorDim scale simulatorTile}
    {a b : targetTile}
    (hleft : Configuration.IsSubconfiguration left joint)
    (hright : Configuration.IsSubconfiguration right joint)
    (hdecodeLeft : R.decode left = some a)
    (hdecodeRight : R.decode right = some b) : Prop :=
    a = b
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_no_common_extension_of_decode_ne
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {left right : Content simulatorDim scale simulatorTile}
    {a b : targetTile}
    (hdecodeLeft : R.decode left = some a)
    (hdecodeRight : R.decode right = some b)
    (hne : a ≠ b) : Prop :=
    ¬ ∃ joint : Content simulatorDim scale simulatorTile,
      Configuration.IsSubconfiguration left joint ∧
        Configuration.IsSubconfiguration right joint
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_decode_none_of_disagreeing_extensions
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {common left right : Content simulatorDim scale simulatorTile}
    {a b : targetTile}
    (hleft : Configuration.IsSubconfiguration common left)
    (hright : Configuration.IsSubconfiguration common right)
    (hdecodeLeft : R.decode left = some a)
    (hdecodeRight : R.decode right = some b)
    (hne : a ≠ b) : Prop :=
    R.decode common = none
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_represented_mono
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large) : Prop :=
    Configuration.IsSubconfiguration (R.represented slice small)
      (R.represented slice large)
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_mem_represented_support_iff
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) : Prop :=
    q ∈ (R.represented slice simulator).support ↔
      ∃ target, R.decode (extract scale simulator (slice.embed q)) = some target
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_represented_empty
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (hempty : R.EmptyUndefined) : Prop :=
    R.represented slice Configuration.empty = Configuration.empty
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_represented_translate_apply
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (v q : Geometry.Position targetDim) : Prop :=
    R.represented slice
        (simulator.translate (scaleVector scale (slice.embed v)))
        (Geometry.Position.translate v q) =
      R.represented slice simulator q
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_represented_translate
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (v : Geometry.Position targetDim) : Prop :=
    R.represented slice
        (simulator.translate (scaleVector scale (slice.embed v))) =
      (R.represented slice simulator).translate v
end
end Tile.Blocks.Representation

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

def mw17Signature_representedOmega_limit
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile) : Prop :=
    (R.representedOmega slice chain).limit =
      R.represented slice chain.limit
end
end Tile.Blocks.Representation

